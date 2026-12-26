import { assert, ensures, implies, type int, requires, total } from "tsproof";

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
  ensures((r) => implies(s.includes(separator), s.endsWith(r) && r.length === s.length - s.indexOf(separator) - separator.length));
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
