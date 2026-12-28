"""Runs functions symbolically, path by path, and asks Z3 to prove what they promise.

Anything this does not know is refused by raising Unsupported. Nothing is guessed.
"""

from __future__ import annotations

import ast
from collections import Counter
from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field

import z3

CONTRACTS = {"requires", "ensures", "invariant", "decreases"}
BUILTINS = {"len", "abs", "min", "max", "range", "all", "any", "int", "bool", "list"}
MAX_PATHS = 1000


class Unsupported(Exception):
    def __init__(self, node: ast.AST, message: str) -> None:
        super().__init__(message)
        self.line = getattr(node, "lineno", 0)


@dataclass(frozen=True)
class List:
    """A list that is only read. `items` has something at every index; only 0 <= i < size counts."""

    items: z3.ArrayRef
    size: z3.ArithRef


Value = z3.ExprRef | List | None


@dataclass
class State:
    env: dict[str, Value]
    facts: list[z3.BoolRef]
    # Set once a loop or call has replaced real values by whatever its contract allows.
    abstract: bool = False

    def fork(self, *facts: z3.BoolRef) -> State:
        return State(dict(self.env), [*self.facts, *facts], self.abstract)


@dataclass
class Failure:
    line: int
    kind: str
    text: str
    reason: str
    example: dict[str, str] = field(default_factory=dict)
    result: str | None = None
    abstract: bool = False


@dataclass
class Report:
    name: str
    line: int
    status: str = "verified"
    goals: int = 0
    proved: int = 0
    terminates: bool = False
    failures: list[Failure] = field(default_factory=list)
    message: str | None = None
    message_line: int | None = None


@dataclass
class Function:
    node: ast.FunctionDef
    params: dict[str, str]
    ret: str
    requires: list[ast.expr]
    ensures: list[ast.Lambda]
    decreases: ast.expr | None
    body: list[ast.stmt]
    local: set[str]


def contract_call(node: ast.AST) -> str | None:
    if isinstance(node, ast.Expr):
        node = node.value
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in CONTRACTS:
        return node.func.id
    return None


def argument(node: ast.Expr) -> ast.expr:
    call = node.value
    assert isinstance(call, ast.Call)
    if len(call.args) != 1 or call.keywords or isinstance(call.args[0], ast.Starred):
        raise Unsupported(node, f"{ast.unparse(call.func)}(...) takes one value")
    return call.args[0]


def bound_names(node: ast.AST) -> Iterator[str]:
    """Every name that running this gives a value to, without going into functions and classes."""
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        yield node.name
        # `global x` in a function changes the module.
        for inner in ast.walk(node):
            if isinstance(inner, ast.Global):
                yield from inner.names
        return
    if isinstance(node, ast.Lambda):
        return
    if isinstance(node, (ast.Import, ast.ImportFrom)):
        for alias in node.names:
            yield alias.asname or alias.name.split(".")[0]
    if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
        yield node.id
    if isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)) and node.name:
        yield node.name
    if isinstance(node, ast.MatchMapping) and node.rest:
        yield node.rest
    for child in ast.iter_child_nodes(node):
        yield from bound_names(child)


class Module:
    def __init__(self, source: str) -> None:
        self.tree = ast.parse(source)
        self.bound: Counter[str] = Counter(n for s in self.tree.body for n in bound_names(s))
        self.functions: dict[str, Function] = {}
        self.reports: dict[str, Report] = {}
        self.contracts: set[str] = set()
        star = False
        for s in ast.walk(self.tree):
            if isinstance(s, ast.ImportFrom):
                star |= any(a.name == "*" for a in s.names)
            # Contracts under another name would be missed, and a missed contract looks like a passed one.
            renamed = isinstance(s, ast.ImportFrom) and s.module == "pyproof" and any(a.asname not in (None, a.name) or a.name == "*" for a in s.names)
            if renamed or (isinstance(s, ast.Import) and any(a.name == "pyproof" for a in s.names)):
                raise ValueError(f"line {s.lineno}: import contracts by name, as in `from pyproof import requires, ensures`")
        for s in self.tree.body:
            if isinstance(s, ast.ImportFrom) and s.module == "pyproof" and s.level == 0:
                self.contracts |= {a.name for a in s.names if a.name in CONTRACTS and a.asname in (None, a.name)}
        for s in self.tree.body:
            if isinstance(s, ast.FunctionDef) and self.has_contract(s):
                report = self.reports[s.name] = Report(s.name, s.lineno)
                try:
                    if star:
                        raise Unsupported(s, "`from ... import *` could replace any name used here; import names one by one")
                    self.functions[s.name] = self.read(s)
                except Unsupported as e:
                    refuse(report, e)
            elif self.has_contract(s):
                for f in ast.walk(s):
                    if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef)) and self.has_contract(f):
                        refuse(self.reports.setdefault(f.name, Report(f.name, f.lineno)), Unsupported(f, "only plain functions at the top level of a file can have contracts"))
                        break
                else:
                    refuse(self.reports.setdefault("<module>", Report("<module>", s.lineno)), Unsupported(s, "contracts belong inside a function"))

    def has_contract(self, node: ast.AST) -> bool:
        return any(contract_call(n) in self.contracts for n in ast.walk(node) if isinstance(n, ast.Call))

    def builtin(self, node: ast.AST, name: str) -> None:
        if self.bound[name]:
            raise Unsupported(node, f"`{name}` is given another meaning in this file")

    def sort(self, node: ast.expr | None, at: ast.AST) -> str:
        if isinstance(node, ast.Constant) and node.value is None:
            return "None"
        text = ast.unparse(node) if node else "nothing"
        if text in ("int", "bool", "list[int]", "list[bool]"):
            for name in ("int", "bool", "list"):
                if name in text:
                    self.builtin(at, name)
            return text
        raise Unsupported(at, f"a type is needed here: int, bool, list[int] or list[bool], not {text}")

    def read(self, f: ast.FunctionDef) -> Function:
        if self.bound[f.name] != 1:
            raise Unsupported(f, f"`{f.name}` is defined more than once")
        if f.decorator_list:
            raise Unsupported(f.decorator_list[0], "decorators can change what a function does, so they are not supported")
        a = f.args
        if a.vararg or a.kwarg:
            raise Unsupported(f, "*args and **kwargs are not supported")
        if getattr(f, "type_params", None):
            raise Unsupported(f, "generic functions are not supported yet")
        params = {p.arg: self.sort(p.annotation, p) for p in [*a.posonlyargs, *a.args, *a.kwonlyargs]}
        if "None" in params.values():
            raise Unsupported(f, "a parameter cannot be None")
        for default in [*a.defaults, *(d for d in a.kw_defaults if d)]:
            if not isinstance(default, ast.Constant) or type(default.value) not in (int, bool):
                raise Unsupported(default, "a default value must be a number, True or False")
        ret = self.sort(f.returns, f)
        body = list(f.body)
        if isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) and isinstance(body[0].value.value, str):
            body.pop(0)
        out = Function(f, params, ret, [], [], None, body, set(params) | {n for s in body for n in bound_names(s)})
        while body and (kind := contract_call(body[0])) in ("requires", "ensures", "decreases"):
            s = body.pop(0)
            self.contract_name(s, kind, out)
            x = argument(s)
            if kind == "requires":
                out.requires.append(x)
            elif kind == "decreases":
                if out.decreases:
                    raise Unsupported(s, "one decreases(...) is enough")
                out.decreases = x
            else:
                if not isinstance(x, ast.Lambda):
                    raise Unsupported(s, "write the promise as a lambda, such as ensures(lambda r: r >= 0)")
                plain = len(x.args.args)
                if x.args.vararg or x.args.kwarg or x.args.kwonlyargs or x.args.posonlyargs or x.args.defaults or plain != (0 if ret == "None" else 1):
                    raise Unsupported(s, "the lambda takes the result and nothing else" if ret != "None" else "this function returns nothing, so write ensures(lambda: ...)")
                out.ensures.append(x)
        return out

    def contract_name(self, node: ast.AST, name: str, f: Function) -> None:
        if name not in self.contracts or self.bound[name] != 1 or name in f.local:
            raise Unsupported(node, f"`{name}` must be the one imported from pyproof")

    def check(self, timeout: int = 10_000) -> list[Report]:
        runs = {name: Run(self, f, self.reports[name], timeout) for name, f in self.functions.items()}
        for run in runs.values():
            run.go()
        # A proof that used another function's promise counts only if that promise is proved.
        def trusted(name: str, seen: frozenset[str] = frozenset()) -> bool:
            return name in seen or (self.reports[name].status == "verified" and all(trusted(c, seen | {name}) for c in runs[name].calls))
        weak = [n for n, r in runs.items() if self.reports[n].status == "verified" and not trusted(n)]
        def ends(name: str, seen: frozenset[str] = frozenset()) -> bool:
            if name in seen or name not in runs or not runs[name].loops_end:
                return False
            return all((c == name and runs[name].f.decreases is not None) or ends(c, seen | {name}) for c in runs[name].calls)
        for name in runs:
            self.reports[name].terminates = self.reports[name].status == "verified" and name not in weak and ends(name)
        for name in weak:
            self.reports[name].status = "conditional"
            self.reports[name].message = "it relies on " + ", ".join(sorted(c for c in runs[name].calls if not trusted(c))) + ", which is not proved"
        return sorted(self.reports.values(), key=lambda r: r.line)


def refuse(report: Report, e: Unsupported) -> None:
    report.status, report.message, report.message_line = "unsupported", str(e), e.line


class Run:
    """One function."""

    def __init__(self, module: Module, f: Function, report: Report, timeout: int) -> None:
        self.m, self.f, self.report, self.timeout = module, f, report, timeout
        self.count = 0
        self.paths = 0
        self.calls: set[str] = set()
        self.loops_end = True
        # Inside a contract, or inside all(...) and any(...), other functions cannot be called.
        self.pure = 0
        # Set while reading a contract that was already checked to make sense.
        self.quiet = 0
        self.local = f.local
        self.result: Value = None

    # ---- values ----

    def fresh(self, name: str, sort: str) -> Value:
        self.count += 1
        name = f"{name}!{self.count}"
        if sort == "int":
            return z3.Int(name)
        if sort == "bool":
            return z3.Bool(name)
        if sort.startswith("list"):
            return List(z3.Array(name, z3.IntSort(), z3.IntSort() if sort == "list[int]" else z3.BoolSort()), z3.Int(name + ".len"))
        return None

    def assume_size(self, v: Value, st: State) -> None:
        if isinstance(v, List):
            st.facts.append(v.size >= 0)

    def sort_of(self, v: Value) -> str:
        if isinstance(v, List):
            return "list[int]" if v.items.range() == z3.IntSort() else "list[bool]"
        if v is None:
            return "None"
        return "int" if z3.is_int(v) else "bool"

    def want(self, v: Value, sort: str, at: ast.AST) -> Value:
        if self.sort_of(v) != sort:
            raise Unsupported(at, f"expected {sort}, found {self.sort_of(v)}: {ast.unparse(at)}")
        return v

    # ---- goals ----

    def prove(self, kind: str, text: str, at: ast.AST, claim: z3.BoolRef, st: State) -> None:
        if self.quiet:
            return
        self.report.goals += 1
        s = z3.Solver()
        s.set("timeout", self.timeout)
        s.add(*st.facts, z3.Not(claim))
        answer = s.check()
        if answer == z3.unsat:
            self.report.proved += 1
        else:
            failure = Failure(getattr(at, "lineno", 0), kind, text, "false" if answer == z3.sat else "undecided", abstract=st.abstract)
            if answer == z3.sat:
                model = s.model()
                failure.example = {p: show(model, v) for p, v in self.entry.items()}
                if kind == "ensures" and self.result is not None:
                    failure.result = show(model, self.result)
            self.report.failures.append(failure)
        st.facts.append(claim)

    # ---- the function ----

    def go(self) -> None:
        try:
            self.run()
        except Unsupported as e:
            refuse(self.report, e)
            self.report.failures = []
        except RecursionError:
            refuse(self.report, Unsupported(self.f.node, "this function is too deeply nested"))
            self.report.failures = []
        else:
            if self.report.failures:
                self.report.status = "not proved"

    def run(self) -> None:
        f = self.f
        st = State({}, [])
        for name, sort in f.params.items():
            st.env[name] = self.fresh(name, sort)
            self.assume_size(st.env[name], st)
        self.entry = dict(st.env)
        for x in f.requires:
            st.facts.append(self.contract(x, st))
        if f.requires:
            s = z3.Solver()
            s.set("timeout", self.timeout)
            s.add(*st.facts)
            if s.check() == z3.unsat:
                self.report.goals += 1
                self.report.failures.append(Failure(f.requires[0].lineno, "requires", " and ".join(ast.unparse(x) for x in f.requires), "contradiction"))
                return
        self.start = None
        if f.decreases:
            self.start = self.measure(f.decreases, st)
        if f.ensures and f.ret != "None":
            self.trivial(st.fork())
        for kind, end in self.block(f.body, st):
            if kind != "next":
                raise Unsupported(f.node, f"`{kind}` outside a loop")
            if f.ret == "None":
                self.leave(None, f.node.body[-1], end)
            else:
                self.prove("return", "every path returns a value", f.node, z3.BoolVal(False), end)

    def trivial(self, st: State) -> None:
        """A promise that holds for any result at all says nothing."""
        r = self.fresh("result", self.f.ret)
        self.assume_size(r, st)
        self.quiet += 1
        try:
            claim = z3.And(*[self.promise(x, r, self.entry, st) for x in self.f.ensures])
        finally:
            self.quiet -= 1
        s = z3.Solver()
        s.set("timeout", self.timeout)
        s.add(*st.facts, z3.Not(claim))
        if s.check() == z3.unsat:
            self.report.goals += 1
            self.report.failures.append(Failure(self.f.ensures[0].lineno, "ensures", " and ".join(ast.unparse(x.body) for x in self.f.ensures), "trivial"))

    def contract(self, x: ast.expr, st: State) -> z3.BoolRef:
        self.pure += 1
        try:
            return self.want(self.ev(x, st), "bool", x)
        finally:
            self.pure -= 1

    def measure(self, x: ast.expr, st: State) -> z3.ArithRef:
        self.pure += 1
        try:
            return self.want(self.ev(x, st), "int", x)
        finally:
            self.pure -= 1

    def promise(self, x: ast.Lambda, result: Value, params: dict[str, Value], st: State) -> z3.BoolRef:
        env = st.env
        st.env = {**params, **{a.arg: result for a in x.args.args}}
        try:
            return self.contract(x.body, st)
        finally:
            st.env = env

    def leave(self, v: Value, at: ast.AST, st: State) -> None:
        self.result = v
        for x in self.f.ensures:
            self.prove("ensures", ast.unparse(x.body), x, self.promise(x, v, self.entry, st), st)
        self.result = None

    # ---- statements ----

    def block(self, body: list[ast.stmt], st: State) -> list[tuple[str, State]]:
        live, done = [st], []
        for s in body:
            following = []
            for x in live:
                for kind, y in self.statement(s, x):
                    (following if kind == "next" else done).append((kind, y))
            live = [y for _, y in following]
            if len(live) + len(done) > MAX_PATHS:
                raise Unsupported(s, "too many paths through this function; split it into smaller ones")
        return done + [("next", x) for x in live]

    def statement(self, s: ast.stmt, st: State) -> list[tuple[str, State]]:
        self.paths += 1
        if self.paths > 50 * MAX_PATHS:
            raise Unsupported(s, "too many paths through this function; split it into smaller ones")
        match s:
            case ast.Pass():
                return [("next", st)]
            case ast.Expr() if kind := contract_call(s):
                raise Unsupported(s, f"{kind}(...) must come first in a {'loop' if kind == 'invariant' else 'function or loop'}")
            case ast.Expr(value=ast.Call()):
                self.ev(s.value, st)
                return [("next", st)]
            case ast.Expr(value=ast.Constant(value=str())):
                return [("next", st)]
            case ast.Assign(targets=[target]):
                self.assign(target, s.value, st)
                return [("next", st)]
            case ast.AnnAssign(target=ast.Name(id=name), value=value) if value is not None:
                sort = self.m.sort(s.annotation, s)
                st.env[name] = self.want(self.ev(value, st), sort, value)
                return [("next", st)]
            case ast.AugAssign(target=ast.Name(id=name)):
                read = ast.copy_location(ast.Name(name, ast.Load()), s)
                st.env[name] = self.ev(ast.copy_location(ast.BinOp(read, s.op, s.value), s), st)
                return [("next", st)]
            case ast.Assert():
                self.prove("assert", ast.unparse(s.test), s, self.want(self.ev(s.test, st), "bool", s.test), st)
                return [("next", st)]
            case ast.Return():
                v = self.ev(s.value, st) if s.value and not (isinstance(s.value, ast.Constant) and s.value.value is None) else None
                if self.sort_of(v) != self.f.ret:
                    raise Unsupported(s, f"this returns {self.sort_of(v)}, but the function says {self.f.ret}")
                self.leave(v, s, st)
                return []
            case ast.If():
                test = self.want(self.ev(s.test, st), "bool", s.test)
                return self.block(s.body, st.fork(test)) + self.block(s.orelse, st.fork(z3.Not(test)))
            case ast.While():
                return self.loop(s, st)
            case ast.For():
                return self.loop(s, st)
            case ast.Break():
                return [("break", st)]
            case ast.Continue():
                return [("continue", st)]
        raise Unsupported(s, f"{type(s).__name__} is not supported yet: {ast.unparse(s).splitlines()[0]}")

    def assign(self, target: ast.expr, value: ast.expr, st: State) -> None:
        if isinstance(target, ast.Name):
            v = self.ev(value, st)
            if v is None:
                raise Unsupported(value, "this has no value")
            st.env[target.id] = v
        elif isinstance(target, ast.Tuple) and isinstance(value, ast.Tuple) and len(target.elts) == len(value.elts) and all(isinstance(t, ast.Name) for t in target.elts):
            vs = [self.ev(x, st) for x in value.elts]
            if any(v is None for v in vs):
                raise Unsupported(value, "one of these has no value")
            for t, v in zip(target.elts, vs):
                assert isinstance(t, ast.Name)
                st.env[t.id] = v
        else:
            raise Unsupported(target, f"only variables can be given a value: {ast.unparse(target)}")

    def loop(self, s: ast.While | ast.For, st: State) -> list[tuple[str, State]]:
        if s.orelse:
            raise Unsupported(s, "`else` on a loop is not supported")
        body, invariants, measure = list(s.body), [], None
        while body and (kind := contract_call(body[0])) in ("invariant", "decreases"):
            first = body.pop(0)
            self.m.contract_name(first, kind, self.f)
            if kind == "invariant":
                invariants.append(argument(first))
            elif measure is not None or isinstance(s, ast.For):
                raise Unsupported(first, "a `for` loop always ends, so it needs no decreases(...)" if isinstance(s, ast.For) else "one decreases(...) is enough")
            else:
                measure = argument(first)
        changed = {n for x in body for n in bound_names(x)}
        counter, low, high = None, None, None
        if isinstance(s, ast.For):
            if not isinstance(s.target, ast.Name):
                raise Unsupported(s.target, "a loop needs one variable")
            counter = s.target.id
            if counter in changed:
                raise Unsupported(s, f"the loop gives `{counter}` another value")
            low, high = self.span(s.iter, st)
        else:
            changed |= set(bound_names(s.test))
            if measure is None:
                self.loops_end = False

        def establish(x: State, at: z3.ArithRef | None, when: str) -> None:
            if counter:
                x.env[counter] = at
            for inv in invariants:
                self.prove("invariant", f"{ast.unparse(inv)} ({when})", inv, self.contract(inv, x), x)

        establish(st.fork(), low, "before the loop")
        # From here on, only the invariants are known about what the loop changes.
        head = st.fork()
        head.abstract = True
        for n in changed & st.env.keys():
            v = st.env[n]
            head.env[n] = self.fresh(n, self.sort_of(v))
            self.assume_size(head.env[n], head)
        for n in changed - st.env.keys():
            head.env.pop(n, None)
        at = None
        if counter:
            at = head.env[counter] = self.fresh(counter, "int")
            head.facts += [low <= at, z3.Or(at <= high, at == low)]
        self.quiet += 1
        try:
            for inv in invariants:
                head.facts.append(self.contract(inv, head))
        finally:
            self.quiet -= 1
        test = at < high if counter else self.want(self.ev(s.test, head), "bool", s.test)
        inside, after = head.fork(test), head.fork(z3.Not(test))
        before = self.measure(measure, inside) if measure is not None else None
        sorts = {n: self.sort_of(head.env[n]) for n in changed & st.env.keys()}
        ends = [after]
        for kind, x in self.block(body, inside):
            if kind == "break":
                ends.append(x)
                continue
            for n, sort in sorts.items():
                if self.sort_of(x.env[n]) != sort:
                    raise Unsupported(s, f"`{n}` changes from {sort} to {self.sort_of(x.env[n])} in this loop")
            establish(x, at + 1 if counter else None, "after each round")
            if measure is not None:
                assert before is not None
                now = self.measure(measure, x)
                self.prove("decreases", ast.unparse(measure), measure, z3.And(before >= 0, now < before), x)
        out = []
        for x in ends:
            # A variable the loop may never have reached has no certain value.
            x.env = {n: v for n, v in x.env.items() if n in st.env and n != counter}
            out.append(("next", x))
        return out

    # ---- expressions ----

    @contextmanager
    def under(self, condition: z3.BoolRef, st: State) -> Iterator[None]:
        """Work something out that is only reached if the condition holds."""
        n = len(st.facts)
        st.facts.append(condition)
        yield
        new = st.facts[n + 1 :]
        del st.facts[n:]
        st.facts += [z3.Implies(condition, x) for x in new]

    def span(self, x: ast.expr, st: State) -> tuple[z3.ArithRef, z3.ArithRef]:
        if not (isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == "range" and 1 <= len(x.args) <= 2 and not x.keywords):
            raise Unsupported(x, f"only range(n) and range(a, b) can be gone through: {ast.unparse(x)}")
        self.builtin(x, "range")
        vs = [self.want(self.ev(a, st), "int", a) for a in x.args]
        return (vs[0], vs[1]) if len(vs) == 2 else (z3.IntVal(0), vs[0])

    def builtin(self, at: ast.AST, name: str) -> None:
        self.m.builtin(at, name)
        if name in self.local:
            raise Unsupported(at, f"`{name}` is given another meaning in this function")

    def ev(self, e: ast.expr, st: State) -> Value:
        match e:
            case ast.Constant(value=bool() as v):
                return z3.BoolVal(v)
            case ast.Constant(value=int() as v):
                return z3.IntVal(v)
            case ast.Name(id=name):
                if name in st.env:
                    return st.env[name]
                raise Unsupported(e, f"`{name}` may have no value here" if name in self.local else f"`{name}` is not a parameter or variable of this function")
            case ast.UnaryOp(op=ast.Not()):
                return z3.Not(self.want(self.ev(e.operand, st), "bool", e.operand))
            case ast.UnaryOp(op=ast.USub()):
                return -self.want(self.ev(e.operand, st), "int", e.operand)
            case ast.UnaryOp(op=ast.UAdd()):
                return self.want(self.ev(e.operand, st), "int", e.operand)
            case ast.BinOp():
                return self.binary(e, st)
            case ast.BoolOp():
                return self.both(e.op, e.values, st)
            case ast.Compare():
                return self.compare(e, st)
            case ast.IfExp():
                test = self.want(self.ev(e.test, st), "bool", e.test)
                with self.under(test, st):
                    a = self.ev(e.body, st)
                with self.under(z3.Not(test), st):
                    b = self.ev(e.orelse, st)
                self.want(b, self.sort_of(a), e.orelse)
                if isinstance(a, List) and isinstance(b, List):
                    return List(z3.If(test, a.items, b.items), z3.If(test, a.size, b.size))
                if a is None:
                    raise Unsupported(e, "this has no value")
                return z3.If(test, a, b)
            case ast.Subscript():
                xs = self.ev(e.value, st)
                if not isinstance(xs, List):
                    raise Unsupported(e, f"only lists have items: {ast.unparse(e.value)}")
                i = self.want(self.ev(e.slice, st), "int", e.slice)
                self.prove("index", f"{ast.unparse(e)} is in the list", e, z3.And(-xs.size <= i, i < xs.size), st)
                return z3.Select(xs.items, z3.If(i < 0, i + xs.size, i))
            case ast.Call(func=ast.Name(id=name)):
                return self.call(name, e, st)
        raise Unsupported(e, f"{type(e).__name__} is not supported yet: {ast.unparse(e)}")

    def both(self, op: ast.boolop, values: list[ast.expr], st: State) -> z3.BoolRef:
        a = self.want(self.ev(values[0], st), "bool", values[0])
        if len(values) == 1:
            return a
        is_and = isinstance(op, ast.And)
        with self.under(a if is_and else z3.Not(a), st):
            b = self.both(op, values[1:], st)
        return z3.And(a, b) if is_and else z3.Or(a, b)

    def binary(self, e: ast.BinOp, st: State) -> z3.ArithRef:
        a = self.want(self.ev(e.left, st), "int", e.left)
        b = self.want(self.ev(e.right, st), "int", e.right)
        match e.op:
            case ast.Add():
                return a + b
            case ast.Sub():
                return a - b
            case ast.Mult():
                return a * b
            case ast.FloorDiv() | ast.Mod():
                self.prove("division", f"{ast.unparse(e.right)} is not 0", e, b != 0, st)
                # Python rounds down. Z3 does so only when dividing by a positive number.
                q = z3.If(b > 0, a / b, (-a) / (-b))
                return q if isinstance(e.op, ast.FloorDiv) else a - b * q
        raise Unsupported(e, f"{type(e.op).__name__} is not supported yet: {ast.unparse(e)}")

    def compare(self, e: ast.Compare, st: State) -> z3.BoolRef:
        def rest(a: Value, left: ast.expr, ops: list[ast.cmpop], rights: list[ast.expr]) -> z3.BoolRef:
            b = self.ev(rights[0], st)
            sort = self.sort_of(a)
            self.want(b, sort, rights[0])
            match ops[0]:
                case ast.Eq() | ast.NotEq() if sort in ("int", "bool"):
                    r = a == b if isinstance(ops[0], ast.Eq) else a != b
                case ast.Lt() if sort == "int":
                    r = a < b
                case ast.LtE() if sort == "int":
                    r = a <= b
                case ast.Gt() if sort == "int":
                    r = a > b
                case ast.GtE() if sort == "int":
                    r = a >= b
                case _:
                    raise Unsupported(e, f"this comparison is not supported on {sort}: {ast.unparse(e)}")
            if len(ops) == 1:
                return r
            # `a < b < c` does not look at c unless a < b.
            with self.under(r, st):
                more = rest(b, rights[0], ops[1:], rights[1:])
            return z3.And(r, more)

        return rest(self.ev(e.left, st), e.left, e.ops, e.comparators)

    def call(self, name: str, e: ast.Call, st: State) -> Value:
        if name in CONTRACTS:
            raise Unsupported(e, f"{name}(...) must be a statement of its own")
        if name in self.local:
            raise Unsupported(e, f"`{name}` is a variable here")
        if name in BUILTINS:
            self.builtin(e, name)
            if e.keywords or any(isinstance(a, ast.Starred) for a in e.args):
                raise Unsupported(e, f"this use of {name} is not supported")
            if name in ("all", "any") and len(e.args) == 1:
                return self.quantified(name == "all", e.args[0], st)
            if name == "len" and len(e.args) == 1:
                xs = self.ev(e.args[0], st)
                if isinstance(xs, List):
                    return xs.size
            elif name == "abs" and len(e.args) == 1:
                v = self.want(self.ev(e.args[0], st), "int", e.args[0])
                return z3.If(v < 0, -v, v)
            elif name in ("min", "max") and len(e.args) >= 2:
                vs = [self.want(self.ev(a, st), "int", a) for a in e.args]
                best = vs[0]
                for v in vs[1:]:
                    best = z3.If(v < best if name == "min" else v > best, v, best)
                return best
            raise Unsupported(e, f"this use of {name} is not supported: {ast.unparse(e)}")
        g = self.m.functions.get(name)
        if not g:
            bad = self.m.reports.get(name)
            raise Unsupported(e, f"`{name}` cannot be used: {bad.message}" if bad else f"`{name}` has no contract in this file")
        if self.pure:
            raise Unsupported(e, f"a contract, all(...) or any(...) cannot call `{name}`")
        args = self.arguments(g, e, st)
        self.calls.add(name)
        env = st.env
        st.env = args
        try:
            for x in g.requires:
                self.quiet += 1
                try:
                    claim = self.contract(x, st)
                finally:
                    self.quiet -= 1
                self.prove("requires", f"{ast.unparse(x)}, needed by {name}", e, claim, st)
            if g is self.f and g.decreases:
                self.quiet += 1
                try:
                    now = self.measure(g.decreases, st)
                finally:
                    self.quiet -= 1
                assert self.start is not None
                self.prove("decreases", f"{ast.unparse(g.decreases)}, for the call to {name}", e, z3.And(self.start >= 0, now < self.start), st)
            r = self.fresh(name, g.ret)
            self.assume_size(r, st)
            st.abstract = True
            self.quiet += 1
            try:
                for p in g.ensures:
                    st.facts.append(self.promise(p, r, args, st))
            finally:
                self.quiet -= 1
        finally:
            st.env = env
        return r

    def arguments(self, g: Function, e: ast.Call, st: State) -> dict[str, Value]:
        a = g.node.args
        order = [p.arg for p in [*a.posonlyargs, *a.args]]
        if len(e.args) > len(order) or any(isinstance(x, ast.Starred) for x in e.args) or any(k.arg is None for k in e.keywords):
            raise Unsupported(e, f"these are not the arguments of {g.node.name}: {ast.unparse(e)}")
        given = dict(zip(order, e.args))
        allowed = {p.arg for p in [*a.args, *a.kwonlyargs]}
        for k in e.keywords:
            if k.arg in given or k.arg not in allowed:
                raise Unsupported(e, f"{g.node.name} cannot take {k.arg} here")
            given[k.arg] = k.value
        defaults = dict(zip(reversed(order), reversed(a.defaults)))
        defaults |= {p.arg: d for p, d in zip(a.kwonlyargs, a.kw_defaults) if d}
        values = {n: self.ev(x, st) for n, x in given.items()}
        out = {}
        for n, sort in g.params.items():
            if n not in given and n not in defaults:
                raise Unsupported(e, f"{g.node.name} also needs {n}")
            out[n] = self.want(values[n] if n in given else self.ev(defaults[n], st), sort, given.get(n, e))
        return out

    def quantified(self, every: bool, x: ast.expr, st: State) -> z3.BoolRef:
        if not isinstance(x, ast.GeneratorExp):
            raise Unsupported(x, "write it as all(... for i in range(...))")
        return self.each(every, x, x.generators, st)

    def each(self, every: bool, x: ast.GeneratorExp, generators: list[ast.comprehension], st: State) -> z3.BoolRef:
        if not generators:
            return self.want(self.ev(x.elt, st), "bool", x.elt)
        g = generators[0]
        if g.is_async or not isinstance(g.target, ast.Name):
            raise Unsupported(x, "write it as all(... for i in range(...))")
        low, high = self.span(g.iter, st)
        i = self.fresh(g.target.id, "int")
        assert isinstance(i, z3.ArithRef)
        env = st.env
        st.env = {**env, g.target.id: i}
        self.pure += 1
        try:
            with self.under(z3.And(low <= i, i < high), st):
                kept = self.both(ast.And(), g.ifs, st) if g.ifs else z3.BoolVal(True)
                with self.under(kept, st):
                    holds = self.each(every, x, generators[1:], st)
        finally:
            self.pure -= 1
            st.env = env
        inside = z3.And(low <= i, i < high, kept)
        return z3.ForAll([i], z3.Implies(inside, holds)) if every else z3.Exists([i], z3.And(inside, holds))


def show(model: z3.ModelRef, v: Value) -> str:
    def plain(x: z3.ExprRef) -> str:
        r = model.eval(x, model_completion=True)
        # The solver may leave a value that depends on all(...) or any(...) open.
        return str(r) if z3.is_int_value(r) or z3.is_true(r) or z3.is_false(r) else "?"

    if isinstance(v, List):
        size = plain(v.size)
        if size == "?":
            return "?"
        n = int(size)
        return "[" + ", ".join([plain(z3.Select(v.items, i)) for i in range(min(n, 8))] + ([f"… {n} items"] if n > 8 else [])) + "]"
    return plain(v) if v is not None else "None"


def check(source: str, timeout: int = 10_000) -> list[Report]:
    """Check every function in the source that has a contract."""
    return Module(source).check(timeout)
