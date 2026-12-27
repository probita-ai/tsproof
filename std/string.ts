import { assert, decreases, ensures, forall, implies, type int, invariant, requires, spec, total } from "tsproof";

/** `s` written `n` times in a row. */
export const repeatTo = (s: string, n: int): string => {
  spec();
  decreases(n);
  return n <= 0 ? "" : repeatTo(s, n - 1) + s;
};

/**
 * `s` written `n` times in a row.
 * @example repeat("ab", 3)
 */
export const repeat = (s: string, n: int): string => {
  total();
  requires(n >= 0);
  ensures((r) => r === repeatTo(s, n));
  let out = "";
  for (let i = 0; i < n; i++) {
    invariant(0 <= i && i <= n);
    invariant(out === repeatTo(s, i));
    decreases(n - i);
    out = out + s;
  }
  return out;
};

/**
 * `s` without `prefix` at the start, or `s` itself if it doesn't start that way.
 * @example removePrefix("user-42", "user-")
 */
export const removePrefix = (s: string, prefix: string): string => {
  total();
  ensures((r) => implies(s.startsWith(prefix), prefix + r === s));
  ensures((r) => implies(!s.startsWith(prefix), r === s));
  return s.startsWith(prefix) ? s.slice(prefix.length) : s;
};

/**
 * `s` without `suffix` at the end, or `s` itself if it doesn't end that way.
 * @example removeSuffix("photo.png", ".png")
 */
export const removeSuffix = (s: string, suffix: string): string => {
  total();
  ensures((r) => implies(s.endsWith(suffix), r + suffix === s));
  ensures((r) => implies(!s.endsWith(suffix), r === s));
  return s.endsWith(suffix) ? s.slice(0, s.length - suffix.length) : s;
};

/**
 * Text before the first `separator`, or all of `s` if there is none.
 * @example before("key=a=b", "=")
 */
export const before = (s: string, separator: string): string => {
  total();
  ensures((r) => implies(s.includes(separator), s.startsWith(r) && r.length === s.indexOf(separator)));
  ensures((r) => implies(!s.includes(separator), r === s));
  const at = s.indexOf(separator);
  return at < 0 ? s : s.slice(0, at);
};

/**
 * Text after the first `separator`, or an empty string if there is none.
 * @example after("key=a=b", "=")
 */
export const after = (s: string, separator: string): string => {
  total();
  ensures((r) => implies(s.includes(separator), s.endsWith(r)));
  ensures((r) => implies(s.includes(separator), r.length === s.length - s.indexOf(separator) - separator.length));
  ensures((r) => implies(!s.includes(separator), r === ""));
  const at = s.indexOf(separator);
  if (at < 0) return "";
  assert(separator.length <= s.length - at);
  return s.slice(at + separator.length);
};

/**
 * The start of `s`, at most `max` UTF-16 units long. An emoji takes two, so it can be cut in half.
 * @example truncate("contract", 4)
 */
export const truncate = (s: string, max: int): string => {
  total();
  requires(max >= 0);
  ensures((r) => s.startsWith(r));
  ensures((r) => r.length === Math.min(s.length, max));
  return s.slice(0, max);
};

/**
 * `s` with `fill` added at the start until it is `length` long. `fill` must be one UTF-16 unit.
 * @example padStart("42", 5, "0")
 */
export const padStart = (s: string, length: int, fill: string): string => {
  total();
  requires(fill.length === 1);
  ensures((r) => r.length === Math.max(s.length, length));
  ensures((r) => r === repeatTo(fill, length - s.length) + s);
  let pad = "";
  for (let n = s.length; n < length; n++) {
    invariant(n >= s.length && (n <= length || n === s.length));
    invariant(pad.length === n - s.length);
    invariant(pad === repeatTo(fill, n - s.length));
    decreases(length - n);
    pad = pad + fill;
  }
  return pad + s;
};

/**
 * `s` with `fill` added at the end until it is `length` long. `fill` must be one UTF-16 unit.
 * @example padEnd("42", 5, ".")
 */
export const padEnd = (s: string, length: int, fill: string): string => {
  total();
  requires(fill.length === 1);
  ensures((r) => r.length === Math.max(s.length, length));
  ensures((r) => r === s + repeatTo(fill, length - s.length));
  let pad = "";
  for (let n = s.length; n < length; n++) {
    invariant(n >= s.length && (n <= length || n === s.length));
    invariant(pad.length === n - s.length);
    invariant(pad === repeatTo(fill, n - s.length));
    decreases(length - n);
    pad = pad + fill;
  }
  return s + pad;
};

/**
 * `s` without any `unit` at the start. `unit` must be one UTF-16 unit.
 * @example trimStart("007", "0")
 */
export const trimStart = (s: string, unit: string): string => {
  total();
  requires(unit.length === 1);
  ensures((r) => s.endsWith(r));
  ensures((r) => r.charAt(0) !== unit);
  ensures((r) => forall(0, s.length - r.length, (i) => s.charAt(i) === unit));
  let i = 0;
  while (i < s.length && s.charAt(i) === unit) {
    invariant(0 <= i && i <= s.length);
    invariant(forall(0, i, (k) => s.charAt(k) === unit));
    decreases(s.length - i);
    i++;
  }
  return s.slice(i);
};

/**
 * `s` without any `unit` at the end. `unit` must be one UTF-16 unit.
 * @example trimEnd("1.500", "0")
 */
export const trimEnd = (s: string, unit: string): string => {
  total();
  requires(unit.length === 1);
  ensures((r) => s.startsWith(r));
  ensures((r) => r.charAt(r.length - 1) !== unit);
  ensures((r) => forall(r.length, s.length, (i) => s.charAt(i) === unit));
  let n = s.length;
  while (n > 0 && s.charAt(n - 1) === unit) {
    invariant(0 <= n && n <= s.length);
    invariant(forall(n, s.length, (k) => s.charAt(k) === unit));
    decreases(n);
    n--;
  }
  return s.slice(0, n);
};

/**
 * `s` with `fill` added on both sides until it is `length` long. If the sides differ, the end gets one more.
 * @example pad("42", 5, "*")
 */
export const pad = (s: string, length: int, fill: string): string => {
  total();
  requires(fill.length === 1);
  ensures((r) => r.length === Math.max(s.length, length));
  ensures((r) => r === (length <= s.length ? s : repeatTo(fill, Math.floor((length - s.length) / 2)) + s + repeatTo(fill, length - s.length - Math.floor((length - s.length) / 2))));
  if (length <= s.length) return s;
  const missing = length - s.length;
  const left = Math.floor(missing / 2);
  const start = padStart(s, s.length + left, fill);
  return padEnd(start, length, fill);
};

/**
 * `text` with its first letter in upper case. The first character must be ASCII, because others can become more than one.
 * @example capitalize("hello world")
 */
export const capitalize = (text: string): string => {
  total();
  requires(text.charAt(0) <= "\u007f");
  ensures((r) => r === text.charAt(0).toUpperCase() + text.slice(1));
  return text.charAt(0).toUpperCase() + text.slice(1);
};

/**
 * `text` with its first letter in lower case. The first character must be ASCII.
 * @example lowerFirst("Hello World")
 */
export const lowerFirst = (text: string): string => {
  total();
  requires(text.charAt(0) <= "\u007f");
  ensures((r) => r === text.charAt(0).toLowerCase() + text.slice(1));
  return text.charAt(0).toLowerCase() + text.slice(1);
};
