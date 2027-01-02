import type ts from "typescript";
import type { Fn } from "./frontend.ts";

export type Scalar = "int" | "number" | "bool" | "string";
export type Lit = string | number | boolean;
export type Sort =
  /** `of` limits a scalar to literal values, as in `"a" | "b"`. */
  | { k: Scalar; of?: Lit[] }
  | { k: "void" | "null" | "undefined" }
  | { k: "array"; elem: Sort }
  | MapSort
  /** `cls` identifies the class, for class instances. */
  | { k: "record"; name: string; fields: Record<string, Sort>; cls?: number }
  | { k: "union"; name: string; alts: Sort[] }
  /** A function given as a parameter, or returned. */
  | FnSort
  | OpaqueSort;
/** A `Map`, a `Set` when there is no `val`, or with `dict` a plain object whose keys are not known in advance. */
export interface MapSort { k: "map"; key: Sort; val?: Sort; dict?: true }
export interface FnSort { k: "fn"; params: Sort[]; ret: Sort }
/**
 * A type parameter: `id` is its position in the list. Its values can be moved around but not looked into.
 * `as` is what a caller filled in, so that a generic contract keeps its meaning when it is used.
 */
export interface OpaqueSort { k: "opaque"; name: string; id: number; as?: Sort }
/** What an `unknown` value is when it is none of the simple types: an object, array, function, symbol or bigint. */
export const OTHER = -1;
export const UNKNOWN: Sort = { k: "union", name: "unknown", alts: [{ k: "number" }, { k: "string" }, { k: "bool" }, { k: "undefined" }, { k: "null" }, { k: "opaque", name: "object", id: OTHER }] };
export const isUnknown = (s: Sort): boolean => s.k === "union" && s.alts.some((a) => a.k === "opaque" && a.id === OTHER);

/** `cols` has one solver array for each simple part of an item, in the order of `leaves`. */
export type ArrayVal = { k: "array"; elem: Sort; cols: string[]; len: string; exact?: boolean };
/** `has` says which keys are in it. `cols` has one solver array for each simple part of a value. The order of the keys is not modelled. */
export type MapVal = MapSort & { has: string; cols: string[]; size: string };
/** Behind a returned function that keeps something: its contract, the parameters it was made with, and what T stands for. */
export interface Closure { inner: Fn; env: Map<ts.Symbol, Val>; types?: Map<number, Sort> }
/** `exact` marks what was made in verified code, so it has nothing but what its type says. `literal` marks an object literal, whose missing optional fields are certainly undefined. */
export type RecordVal = { k: "record"; name: string; fields: Record<string, Val>; cls?: number; literal?: boolean; exact?: boolean; closure?: Closure };
/** A symbolic value. Scalars carry one SMT term; records are flattened into their fields. */
export type Val =
  | { k: Scalar; t: string; lit?: Lit; of?: Lit[] }
  | { k: "void" | "null" | "undefined" }
  | ArrayVal
  | RecordVal
  | MapVal
  /** An unknown but fixed function: the same input always gives the same result. The solver sees arrays indexed by the arguments, one for each simple part of the result. */
  | (FnSort & { ts: string[] })
  | (OpaqueSort & { parts: string[] })
  /** `tag` is the index of the alternative that holds. */
  | { k: "union"; name: string; tag: string; alts: Val[] }
  /** An array or object that can change. Its contents are in the state, so every alias sees each write. */
  | { k: "ref"; id: number }
  /** The payload of a union alternative that does not hold. */
  | { k: "absent"; sort: Sort };

/** Raised for anything outside the supported subset. Never swallowed: it fails the function. */
export class Unsupported extends Error {
  node: ts.Node;
  constructor(node: ts.Node, message: string) {
    super(message);
    this.node = node;
  }
}

/** A contract uses a value where only certain literals fit, and it may be another one. */
export class TooNarrow extends Unsupported {}

/** The type without any limits to literal values. */
export const widen = (s: Sort): Sort => {
  switch (s.k) {
    case "array": return { k: "array", elem: widen(s.elem) };
    case "record": return { ...s, fields: Object.fromEntries(Object.entries(s.fields).map(([f, x]) => [f, widen(x)])) };
    case "map": return { ...s, key: widen(s.key), ...(s.val && { val: widen(s.val) }) };
    case "union": return { ...s, alts: s.alts.map(widen) };
    case "int": case "number": case "bool": case "string": return { k: s.k };
    default: return s;
  }
};

/** The same, but the items of an array, Map or Set keep their limits, because those types cannot be mixed. */
export const loosen = (s: Sort): Sort => {
  if (s.k === "record") return { ...s, fields: Object.fromEntries(Object.entries(s.fields).map(([f, x]) => [f, loosen(x)])) };
  if (s.k === "union") return { ...s, alts: s.alts.map(loosen) };
  return s.k === "array" || s.k === "map" ? s : widen(s);
};

/** Whether every value of type `from` is surely a `to`, as far as limits to literal values go. */
export const covers = (to: Sort, from: Sort): boolean => {
  if (from.k === "union") return from.alts.every((a) => covers(to, a));
  if (to.k === "union") return to.alts.some((a) => a.k === from.k && sameSort(widen(a), widen(from)) && covers(a, from));
  if (to.k === "array" && from.k === "array") return covers(to.elem, from.elem);
  if (to.k === "map" && from.k === "map") return covers(to.key, from.key) && (!to.val || !from.val || covers(to.val, from.val));
  if (to.k === "record" && from.k === "record") return Object.entries(from.fields).every(([f, x]) => !Object.hasOwn(to.fields, f) || covers(to.fields[f]!, x));
  const limit = (to as { of?: Lit[] }).of;
  return !limit || !!(from as { of?: Lit[] }).of?.every((l) => limit.includes(l));
};

/** JavaScript strings are UTF-16, so each code unit becomes one solver character and lengths agree. */
export const smtString = (s: string): string =>
  `"${s.split("").map((c) => (/[A-Za-z0-9 ]/.test(c) ? c : `\\u{${c.charCodeAt(0).toString(16)}}`)).join("")}"`;

export const MAX_SAFE = "9007199254740991";
export const smtScalar = (s: Scalar): string => ({ int: "Int", bool: "Bool", number: "Float64", string: "String" })[s];
export const smtInt = (n: number): string => (n < 0 ? `(- ${BigInt(-n)})` : `${BigInt(n)}`);
export const inRange = (t: string): string => `(and (<= (- ${MAX_SAFE}) ${t}) (<= ${t} ${MAX_SAFE}))`;

/** Exact bit pattern, so no decimal rounding happens inside the solver. */
export const smtDouble = (n: number): string => {
  if (Number.isNaN(n)) return "(_ NaN 11 53)";
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, n);
  const bits = view.getBigUint64(0).toString(2).padStart(64, "0");
  return `(fp #b${bits[0]} #b${bits.slice(1, 12)} #b${bits.slice(12)})`;
};

export const showSort = (s: Sort | Val): string => {
  switch (s.k) {
    case "array": return s.elem.k === "union" || s.elem.k === "fn" ? `(${showSort(s.elem)})[]` : `${showSort(s.elem)}[]`;
    case "record": case "union": return s.name;
    case "map": return s.dict ? `Record<string, ${showSort(s.val!)}>` : s.val ? `Map<${showSort(s.key)}, ${showSort(s.val)}>` : `Set<${showSort(s.key)}>`;
    case "bool": return "boolean";
    case "ref": return "an array or object";
    case "fn": return `(${s.params.map(showSort).join(", ")}) => ${showSort(s.ret)}`;
    case "opaque": return s.name;
    case "absent": return showSort(s.sort);
    default: return s.k;
  }
};

/** A type as text. Written out by hand, because a field can have any name, also `name`. */
const describe = (s: Sort, classes: "number" | "name", anyOrder = false): string => {
  const go = (x: Sort): string => {
    switch (x.k) {
      case "array": return `[${go(x.elem)}]`;
      case "map": return `map${x.dict ? "*" : ""}<${go(x.key)},${x.val ? go(x.val) : ""}>`;
      case "record": return `${x.cls !== undefined ? `class ${classes === "name" ? x.name : x.cls} ` : ""}{${Object.entries(x.fields).map(([f, y]) => `${JSON.stringify(f)}:${go(y)}`).join()}}`;
      case "union": { const alts = x.alts.map(go); return `(${(anyOrder ? alts.sort() : alts).join("|")})`; }
      case "fn": return `(${x.params.map(go).join()})=>${go(x.ret)}`;
      case "opaque": return `#${x.id}${x.as ? `=${go(x.as)}` : ""}`;
      case "void": case "null": case "undefined": return x.k;
      default: return `${x.k}${x.of ? JSON.stringify(x.of) : ""}`;
    }
  };
  return go(s);
};
/** The whole type as text, for when two uses must have exactly the same one. */
export const exactly = (s: Sort): string => describe(s, "number");
/** For two versions of a program, where a class keeps its name but not its number. Within one program, use sameSort. */
export const shapeOf = (s: Sort): string => describe(s, "name");
/** The same type, down to which class it is. */
export const sameSort = (a: Sort, b: Sort): boolean => exactly(a) === exactly(b);
/** The same type, also if a union is written in another order. */
export const sameType = (a: Sort, b: Sort): boolean => describe(a, "number", true) === describe(b, "number", true);
/** Whether a value of each type could have the same contents. */
const overlap = (a: Sort, b: Sort): boolean => {
  if (a.k === "union") return a.alts.some((x) => overlap(x, b));
  if (b.k === "union") return b.alts.some((x) => overlap(a, x));
  // A type argument is never null or undefined, and OTHER is never a simple value.
  for (const [x, y] of [[a, b], [b, a]] as const) if (x.k === "opaque") return x.id === OTHER ? !isScalar(y) && y.k !== "null" && y.k !== "undefined" : y.k !== "null" && y.k !== "undefined";
  if (a.k === "fn" || b.k === "fn") return a.k === b.k;
  if (a.k === "record" && b.k === "record") return [...new Set([...Object.keys(a.fields), ...Object.keys(b.fields)])].every((f) => overlap(Object.hasOwn(a.fields, f) ? a.fields[f]! : { k: "undefined" }, Object.hasOwn(b.fields, f) ? b.fields[f]! : { k: "undefined" }));
  // Any two of these can be empty.
  if ((a.k === "map" && (b.k === "map" || b.k === "record")) || (b.k === "map" && a.k === "record")) return true;
  const x = (a as { of?: Lit[] }).of, y = (b as { of?: Lit[] }).of;
  return (a.k === b.k || (isNumeric(a) && isNumeric(b))) && (!x || !y || x.some((l) => y.includes(l)));
};
const isNumeric = (s: Sort): boolean => s.k === "int" || s.k === "number";
/** Whether a value of type `from` can be used as a `to`, which may have more optional fields. */
export const takes = (to: Sort, from: Sort): boolean => {
  if (from.k === "union") return from.alts.every((a) => takes(to, a));
  if (to.k === "union") return to.alts.some((a) => takes(a, from));
  if (to.k === "record" && from.k === "record") return to.cls === from.cls && Object.keys(from.fields).every((f) => Object.hasOwn(to.fields, f)) && Object.entries(to.fields).every(([f, x]) => takes(x, Object.hasOwn(from.fields, f) ? from.fields[f]! : { k: "undefined" }));
  if (from.k === "array" || from.k === "map") return sameSort(to, from);
  return sameSort(widen(to), widen(from)) && covers(to, from);
};
/**
 * Whether two values of this type can have the same contents and yet be different alternatives, as in `A | B` for two
 * classes with the same fields. The solver would call those different, and equal(...) at run time would not.
 */
export const ambiguous = (s: Sort): boolean => {
  switch (s.k) {
    case "union": return s.alts.some((a, i) => ambiguous(a) || s.alts.some((b, j) => j > i && overlap(a, b)));
    case "array": return ambiguous(s.elem);
    case "record": return Object.values(s.fields).some(ambiguous);
    // At run time a key that is there with the value undefined counts like one that is not there.
    case "map": return !!s.val && (ambiguous(s.val) || (!!s.dict && overlap(s.val, { k: "undefined" })));
    default: return false;
  }
};
/**
 * Whether an object of type `a` could end up where a `b` is kept. Only a clear no counts: field order, literal types,
 * missing optional fields and extra fields of a child class all make no difference to which object it is.
 */
export const couldBe = (a: Sort, b: Sort): boolean => {
  if (a.k === "union") return a.alts.some((x) => couldBe(x, b));
  if (b.k === "union") return b.alts.some((x) => couldBe(a, x));
  if (a.k === "opaque" || b.k === "opaque" || a.k === "fn" || b.k === "fn") return true;
  if (a.k === "array" && b.k === "array") return couldBe(a.elem, b.elem);
  if (a.k === "map" && b.k === "map") return a.dict === b.dict && couldBe(a.key, b.key) && (a.val && b.val ? couldBe(a.val, b.val) : a.val === b.val);
  if (a.k === "record" && b.k === "record") return Object.entries(b.fields).every(([f, s]) => (Object.hasOwn(a.fields, f) ? couldBe(a.fields[f]!, s) : couldBe({ k: "undefined" }, s)));
  return a.k === b.k || (a.k === "int" && b.k === "number");
};
/** Every array and object that a value of this type can lead to, also through a function. */
export const partsOf = (s: Sort): Sort[] => {
  switch (s.k) {
    case "array": return [s, ...partsOf(s.elem)];
    case "record": return [s, ...Object.values(s.fields).flatMap(partsOf)];
    case "map": return s.val ? partsOf(s.val) : [];
    case "union": return s.alts.flatMap(partsOf);
    case "fn": return [...s.params, s.ret].flatMap(partsOf);
    default: return [];
  }
};
export const isScalar = (v: Val | Sort): v is Extract<Val, { k: Scalar }> => v.k === "int" || v.k === "number" || v.k === "bool" || v.k === "string";
export const holdsAggregate = (s: Sort): boolean => s.k === "array" || s.k === "record" || s.k === "map" || (s.k === "union" && s.alts.some(holdsAggregate));

/** Combine alternatives, merging literals of one type. */
export const unionOf = (parts: Sort[], name?: string): Sort => {
  const alts: Sort[] = [];
  for (const p of parts.flatMap((x) => (x.k === "union" ? x.alts : [x]))) {
    const same = alts.findIndex((a) => (isScalar(a as Val) ? a.k === p.k : sameSort(a, p)));
    if (same < 0) alts.push(p);
    else if (isScalar(p as Val)) {
      const a = alts[same] as { k: Scalar; of?: Lit[] }, b = p as { k: Scalar; of?: Lit[] };
      alts[same] = a.of && b.of ? { k: a.k, of: [...new Set([...a.of, ...b.of])] } : { k: a.k };
    }
  }
  return alts.length === 1 ? alts[0]! : { k: "union", name: name ?? alts.map(showSort).join(" | "), alts };
};

/** The solver types that hold a value of this type: one for each simple part. */
export const leaves = (s: Sort): string[] => {
  switch (s.k) {
    case "array": return [...leaves(s.elem).map((l) => `(Array Int ${l})`), "Int"];
    case "record": return Object.values(s.fields).flatMap(leaves);
    case "map": { const [key] = leaves(s.key); return [`(Array ${key} Bool)`, ...(s.val ? leaves(s.val).map((l) => `(Array ${key} ${l})`) : []), "Int"]; }
    case "union": return ["Int", ...s.alts.flatMap(leaves)];
    case "void": case "null": case "undefined": return [];
    case "fn": { const given = s.params.flatMap(leaves).join(" "); return leaves(s.ret).map((r) => (given ? `(Array ${given} ${r})` : r)); }
    case "opaque": return s.as ? leaves(s.as) : ["TsAny"];
    default: return [smtScalar(s.k)];
  }
};
/** Put a value back together from its simple parts. */
export const assemble = (s: Sort, parts: string[]): Val => {
  const rest = [...parts];
  const next = (x: Sort): Val => {
    switch (x.k) {
      case "array": { const cols = rest.splice(0, leaves(x.elem).length); return { k: "array", elem: x.elem, cols, len: rest.shift()! }; }
      case "record": return { k: "record", name: x.name, cls: x.cls, fields: Object.fromEntries(Object.entries(x.fields).map(([f, y]) => [f, next(y)])) };
      case "map": { const has = rest.shift()!, cols = rest.splice(0, x.val ? leaves(x.val).length : 0); return { ...x, has, cols, size: rest.shift()! }; }
      case "union": { const tag = rest.shift()!; return { k: "union", name: x.name, tag, alts: x.alts.map(next) }; }
      case "void": case "null": case "undefined": return { k: x.k };
      case "fn": return { ...x, ts: rest.splice(0, leaves(x.ret).length) };
      case "opaque": return { ...x, parts: rest.splice(0, leaves(x).length) };
      default: return { k: x.k, t: rest.shift()!, of: x.of };
    }
  };
  return next(s);
};
/** Some value of the type, for a part that is never looked at. */
export const blank = (s: Sort): string[] => {
  switch (s.k) {
    case "array": { const l = leaves(s.elem); return [...blank(s.elem).map((b, i) => `((as const (Array Int ${l[i]})) ${b})`), "0"]; }
    case "record": return Object.values(s.fields).flatMap(blank);
    case "map": { const l = leaves(s); return ["false", ...(s.val ? blank(s.val) : [])].map((b, i) => `((as const ${l[i]}) ${b})`).concat("0"); }
    case "union": return ["0", ...s.alts.flatMap(blank)];
    case "void": case "null": case "undefined": return [];
    case "fn": { const l = leaves(s), given = s.params.flatMap(leaves).length; return blank(s.ret).map((b, i) => (given ? `((as const ${l[i]}) ${b})` : b)); }
    case "opaque": return s.as ? blank(s.as) : ["ts_any"];
    case "int": return [s.of ? smtInt(s.of[0] as number) : "0"];
    case "number": return [smtDouble(s.of ? (s.of[0] as number) : 0)];
    case "bool": return [String(s.of?.[0] ?? false)];
    case "string": return [smtString(String(s.of?.[0] ?? ""))];
  }
};

/** Fill in type parameters. */
export const fill = (s: Sort, types: Map<number, Sort>): Sort => {
  const go = (x: Sort): Sort => fill(x, types);
  switch (s.k) {
    case "opaque": return types.get(s.id) ?? s;
    case "array": return { k: "array", elem: go(s.elem) };
    case "record": return { ...s, fields: Object.fromEntries(Object.entries(s.fields).map(([f, x]) => [f, go(x)])) };
    case "map": return s.val ? { ...s, val: go(s.val) } : s;
    case "union": return isGeneric(s) ? unionOf(s.alts.map(go)) : s;
    case "fn": return { k: "fn", params: s.params.map(go), ret: go(s.ret) };
    default: return s;
  }
};
/** Remember what was filled in, but keep it out of reach: a generic contract may not look inside. */
export const seal = (s: Sort, types: Map<number, Sort>): Sort => {
  const go = (x: Sort): Sort => seal(x, types);
  switch (s.k) {
    case "opaque": return s.id === OTHER ? s : { ...s, as: types.get(s.id)! };
    case "array": return { k: "array", elem: go(s.elem) };
    case "record": return { ...s, fields: Object.fromEntries(Object.entries(s.fields).map(([f, x]) => [f, go(x)])) };
    case "map": return s.val ? { ...s, val: go(s.val) } : s;
    case "union": return { ...s, alts: s.alts.map(go) };
    case "fn": return { k: "fn", params: s.params.map(go), ret: go(s.ret) };
    default: return s;
  }
};
export const isGeneric = (s: Sort): boolean => {
  switch (s.k) {
    case "opaque": return true;
    case "array": return isGeneric(s.elem);
    case "record": return Object.values(s.fields).some(isGeneric);
    case "map": return !!s.val && isGeneric(s.val);
    case "union": return s.alts.some(isGeneric);
    case "fn": return s.params.some(isGeneric) || isGeneric(s.ret);
    default: return false;
  }
};

/** What a function gives for these simple parts of its arguments. Without any, it is always the same value. */
export const resultOf = (t: string, args: string[]): string => (args.length ? `(select ${t} ${args.join(" ")})` : t);

/**
 * A returned function that keeps something between calls is an object with what it keeps as fields. It has a class number
 * below zero, which no type that is written out ever has, so it can only be called.
 */
export const isClosure = (s: Sort | Val): boolean => s.k === "record" && s.cls !== undefined && s.cls < 0;
export const hasClosure = (s: Sort): boolean => isClosure(s) || (s.k === "record" ? Object.values(s.fields).some(hasClosure) : s.k === "union" ? s.alts.some(hasClosure) : s.k === "array" ? hasClosure(s.elem) : s.k === "map" && !!s.val && hasClosure(s.val));

export const itemAt = (a: ArrayVal, i: string): Val => assemble(a.elem, a.cols.map((c) => `(select ${c} ${i})`));

/** What a map holds for a key, which means something only if the key is there. */
export const valueAt = (m: MapVal, key: string): Val => assemble(m.val!, m.cols.map((c) => `(select ${c} ${key})`));

export const and = (xs: string[]): string => (xs.length === 0 ? "true" : xs.length === 1 ? xs[0]! : `(and ${xs.join(" ")})`);

/** Definitions of JavaScript operators whose SMT-LIB namesakes behave differently. */
export const PRELUDE = `
(define-fun js_floordiv ((a Int) (b Int)) Int (ite (> b 0) (div a b) (div (- a) (- b))))
(define-fun js_ceildiv ((a Int) (b Int)) Int (- (js_floordiv (- a) b)))
(define-fun js_truncdiv ((a Int) (b Int)) Int (ite (>= a 0) (div a b) (- (div (- a) b))))
(define-fun js_rem ((a Int) (b Int)) Int (ite (>= a 0) (mod a b) (- (mod (- a) b))))
(define-fun js_int32 ((a Int)) Int (- (mod (+ a 2147483648) 4294967296) 2147483648))
(define-fun js_fmin ((a Float64) (b Float64)) Float64
  (ite (or (fp.isNaN a) (fp.isNaN b)) (_ NaN 11 53)
  (ite (fp.eq a b) (ite (fp.isNegative a) a b) (ite (fp.lt a b) a b))))
(define-fun js_fmax ((a Float64) (b Float64)) Float64
  (ite (or (fp.isNaN a) (fp.isNaN b)) (_ NaN 11 53)
  (ite (fp.eq a b) (ite (fp.isNegative a) b a) (ite (fp.gt a b) a b))))
(define-fun js_clip ((i Int) (n Int)) Int (ite (< i 0) (ite (< (+ n i) 0) 0 (+ n i)) (ite (> i n) n i)))
`;

const LETTER = (from: string, to: string, by: string): string =>
  `(ite (and (str.<= "${from}" c) (str.<= c "${to}") (= (str.len c) 1)) (str.from_code (${by} (str.to_code c) 32)) c)`;
const range = (a: string, b = a): string => `(re.range "\\u{${a}}" "\\u{${b}}")`;

/** Names used inside spec functions, each with its solver type. Any goal may reach them. */
export const SHARED = new Map<string, string>();

/** Values of a type parameter. Nothing is known about them except whether two are the same. */
export const ANY = "(declare-sort TsAny 0)\n(declare-const ts_any TsAny)";

/** Everything `trim` removes. */
export const SPACE = `(re.union ${[range("9", "d"), range("20"), range("a0"), range("1680"), range("2000", "200a"), range("2028", "2029"), range("202f"), range("205f"), range("3000"), range("feff")].join(" ")})`;
export const ASCII = `(re.* ${range("0", "7f")})`;

/** Definitions for some string methods. Only goals that use one get it, because extra definitions slow the others. */
export const STRINGS: Record<string, string> = {
  js_repeat: `(define-fun-rec js_repeat ((s String) (n Int)) String (ite (<= n 0) "" (str.++ (js_repeat s (- n 1)) s)))`,
  // These have no definition in the solver. Each use states exactly what the result is.
  js_lastindex: "(declare-fun js_lastindex (String String) Int)",
  js_trimstart: "(declare-fun js_trimstart (String) String)",
  js_trimend: "(declare-fun js_trimend (String) String)",
  js_upper: "(declare-fun js_upper (String) String)",
  js_lower: "(declare-fun js_lower (String) String)",
  js_up1: `(define-fun js_up1 ((c String)) String ${LETTER("a", "z", "-")})`,
  js_low1: `(define-fun js_low1 ((c String)) String ${LETTER("A", "Z", "+")})`,
};
