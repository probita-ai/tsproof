"""The command line: `pyproof check <files or folders>`."""

from __future__ import annotations

import argparse
import json
from dataclasses import asdict
from importlib.metadata import version
from pathlib import Path

from .verify import Failure, Report, check

MARKS = {"verified": "✓", "conditional": "~", "not proved": "✗", "unsupported": "✗"}


def explain(f: Failure) -> list[str]:
    if f.reason == "contradiction":
        return ["no input satisfies this, so everything about it would be true"]
    if f.reason == "trivial":
        return ["this holds for every result, so it promises nothing"]
    if f.reason == "undecided":
        return ["the solver could not decide this in time; try a stronger invariant or a longer --timeout"]
    if not f.example and f.result is None:
        return []
    values = [f"{k} = {v}" for k, v in f.example.items()] + ([f"result = {f.result}"] if f.result is not None else [])
    return [("possible, as far as the invariants and contracts say: " if f.abstract else "counterexample: ") + ", ".join(values)]


def text(path: Path, r: Report) -> str:
    goals = f"{r.proved}/{r.goals} goals"
    ending = "" if r.status != "verified" else ", always ends" if r.terminates else ", may not end"
    lines = [f"{MARKS[r.status]} {r.status:<11} {r.name}  {goals}{ending}  {path}:{r.line}"]
    if r.message:
        lines.append(f"    {path}:{r.message_line or r.line}  {r.message}")
    for f in r.failures:
        lines.append(f"    ✗ {f.kind}: {f.text}  {path}:{f.line}")
        lines += [f"      {x}" for x in explain(f)]
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    solver = version("z3-solver")
    parser = argparse.ArgumentParser(prog="pyproof", description="Prove that Python functions meet their contracts.")
    parser.add_argument("--version", action="version", version=f"pyproof {version('pyproof')}, z3-solver {solver}")
    commands = parser.add_subparsers(dest="command", required=True)
    c = commands.add_parser("check", help="exit with 0 only if everything is proved")
    c.add_argument("paths", nargs="+", type=Path)
    c.add_argument("--timeout", type=int, default=10_000, metavar="MS", help="time for each goal (default 10000)")
    c.add_argument("--json", action="store_true", help="print a JSON report")
    args = parser.parse_args(argv)

    files, errors, found = [], [], []
    for p in args.paths:
        if p.is_dir():
            files += sorted(x for x in p.rglob("*.py") if not any(part.startswith(".") for part in x.relative_to(p).parts))
        else:
            files.append(p)
    for path in files:
        try:
            found += [(path, r) for r in check(path.read_text(encoding="utf-8"), args.timeout)]
        except (OSError, SyntaxError, ValueError) as e:
            errors.append(f"{path}: {e}")
    if not found and not errors:
        errors.append("no functions with contracts found")
    ok = not errors and all(r.status == "verified" for _, r in found)
    if args.json:
        print(json.dumps({"schema": 1, "solver": f"z3-solver {solver}", "ok": ok, "functions": [{"file": str(p), **asdict(r)} for p, r in found], "errors": errors}, indent=2))
        return 0 if ok else 1
    for path, r in found:
        print(text(path, r))
    for e in errors:
        print(f"error {e}")
    counts = {s: sum(r.status == s for _, r in found) for s in MARKS}
    summary = ", ".join(f"{n} {s}" for s, n in counts.items() if n or s == "verified")
    print(f"\n{'PASS' if ok else 'FAIL'}  {summary}  (z3-solver {solver})")
    return 0 if ok else 1
