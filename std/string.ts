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
  ensures((r: string) => r === repeatTo(s, n));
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
  ensures((r: string) => implies(s.startsWith(prefix), prefix + r === s));
  ensures((r: string) => implies(!s.startsWith(prefix), r === s));
  return s.startsWith(prefix) ? s.slice(prefix.length) : s;
};

/**
 * `s` without `suffix` at the end, or `s` itself if it doesn't end that way.
 * @example removeSuffix("photo.png", ".png")
 */
export const removeSuffix = (s: string, suffix: string): string => {
  total();
  ensures((r: string) => implies(s.endsWith(suffix), r + suffix === s));
  ensures((r: string) => implies(!s.endsWith(suffix), r === s));
  return s.endsWith(suffix) ? s.slice(0, s.length - suffix.length) : s;
};

/**
 * Text before the first `separator`, or all of `s` if there is none.
 * @example before("key=a=b", "=")
 */
export const before = (s: string, separator: string): string => {
  total();
  ensures((r: string) => implies(s.includes(separator), s.startsWith(r) && r.length === s.indexOf(separator)));
  ensures((r: string) => implies(!s.includes(separator), r === s));
  const at = s.indexOf(separator);
  return at < 0 ? s : s.slice(0, at);
};

/**
 * Text after the first `separator`, or an empty string if there is none.
 * @example after("key=a=b", "=")
 */
export const after = (s: string, separator: string): string => {
  total();
  ensures((r: string) => implies(s.includes(separator), s.endsWith(r)));
  ensures((r: string) => implies(s.includes(separator), r.length === s.length - s.indexOf(separator) - separator.length));
  ensures((r: string) => implies(!s.includes(separator), r === ""));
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
  ensures((r: string) => s.startsWith(r));
  ensures((r: string) => r.length === Math.min(s.length, max));
  return s.slice(0, max);
};

/**
 * `s` with `fill` added at the start until it is `length` long. `fill` must be one UTF-16 unit.
 * @example padStart("42", 5, "0")
 */
export const padStart = (s: string, length: int, fill: string): string => {
  total();
  requires(fill.length === 1);
  ensures((r: string) => r.length === Math.max(s.length, length));
  ensures((r: string) => r === repeatTo(fill, length - s.length) + s);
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
  ensures((r: string) => r.length === Math.max(s.length, length));
  ensures((r: string) => r === s + repeatTo(fill, length - s.length));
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
  ensures((r: string) => s.endsWith(r));
  ensures((r: string) => r.charAt(0) !== unit);
  ensures((r: string) => forall(0, s.length - r.length, (i) => s.charAt(i) === unit));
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
  ensures((r: string) => s.startsWith(r));
  ensures((r: string) => r.charAt(r.length - 1) !== unit);
  ensures((r: string) => forall(r.length, s.length, (i) => s.charAt(i) === unit));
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
  ensures((r: string) => r.length === Math.max(s.length, length));
  ensures((r: string) => r === (length <= s.length ? s : repeatTo(fill, Math.floor((length - s.length) / 2)) + s + repeatTo(fill, length - s.length - Math.floor((length - s.length) / 2))));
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
  ensures((r: string) => r === text.charAt(0).toUpperCase() + text.slice(1));
  return text.charAt(0).toUpperCase() + text.slice(1);
};

/**
 * `text` with its first letter in lower case. The first character must be ASCII.
 * @example lowerFirst("Hello World")
 */
export const lowerFirst = (text: string): string => {
  total();
  requires(text.charAt(0) <= "\u007f");
  ensures((r: string) => r === text.charAt(0).toLowerCase() + text.slice(1));
  return text.charAt(0).toLowerCase() + text.slice(1);
};

/**
 * Whether `text` is one or more of the digits 0 to 9, and nothing else.
 * @example isDigits("042")
 */
export const isDigits = (text: string): boolean => {
  total();
  ensures((r: boolean) => r === (text !== "" && forall(0, text.length, (i) => text.charAt(i) >= "0" && text.charAt(i) <= "9")));
  for (let i = 0; i < text.length; i++) {
    invariant(0 <= i && i <= text.length);
    invariant(forall(0, i, (k) => text.charAt(k) >= "0" && text.charAt(k) <= "9"));
    decreases(text.length - i);
    const c = text.charAt(i);
    if (c < "0" || c > "9") return false;
  }
  return text !== "";
};

/**
 * The whole number written in `text`, or `other` if it is anything else than 1 to 15 digits.
 * Unlike `parseInt`, it does not accept text that only begins with a number, such as "12px".
 * @example parseIntOr("12px", 0)
 */
export const parseIntOr = (text: string, other: int): int => {
  total();
  ensures((r: int) => r === (text !== "" && text.length <= 15 && forall(0, text.length, (i) => text.charAt(i) >= "0" && text.charAt(i) <= "9") ? parseInt(text, 10) : other));
  return text.length <= 15 && isDigits(text) ? parseInt(text, 10) : other;
};

/**
 * `text` with `&`, `<`, `>` and both kinds of quotes written as HTML entities, so that it is shown as it is.
 * @example escape("<b>")
 */
export const escape = (text: string): string => {
  total();
  ensures((r: string) => !r.includes("<") && !r.includes(">") && !r.includes('"') && !r.includes("'"));
  ensures((r: string) => implies(forall(0, text.length, (i) => text.charAt(i) !== "&" && text.charAt(i) !== "<" && text.charAt(i) !== ">" && text.charAt(i) !== '"' && text.charAt(i) !== "'"), r === text));
  let out = "";
  for (let i = 0; i < text.length; i++) {
    invariant(0 <= i && i <= text.length);
    invariant(!out.includes("<") && !out.includes(">") && !out.includes('"') && !out.includes("'"));
    invariant(implies(forall(0, i, (k) => text.charAt(k) !== "&" && text.charAt(k) !== "<" && text.charAt(k) !== ">" && text.charAt(k) !== '"' && text.charAt(k) !== "'"), out === text.slice(0, i)));
    decreases(text.length - i);
    const c = text.charAt(i);
    out = out + (c === "&" ? "&amp;" : c === "<" ? "&lt;" : c === ">" ? "&gt;" : c === '"' ? "&quot;" : c === "'" ? "&#39;" : c);
  }
  return out;
};

/** Whether `c` is an ASCII letter or digit. */
const isWordCharacter = (c: string): boolean => {
  total();
  requires(c.length === 1);
  ensures((r: boolean) => r === ((c >= "a" && c <= "z") || (c >= "A" && c <= "Z") || (c >= "0" && c <= "9")));
  return (c >= "a" && c <= "z") || (c >= "A" && c <= "Z") || (c >= "0" && c <= "9");
};

/**
 * Whether a new word starts at `i`: after something that is no letter or digit, at a capital after a small letter or
 * digit, and at the last capital of several when a small letter follows, as in "HTMLPage".
 */
const startsWord = (text: string, i: int): boolean => {
  total();
  requires(0 <= i && i < text.length);
  ensures((r: boolean) => implies(r, (text.charAt(i) >= "a" && text.charAt(i) <= "z") || (text.charAt(i) >= "A" && text.charAt(i) <= "Z") || (text.charAt(i) >= "0" && text.charAt(i) <= "9")));
  const c = text.charAt(i);
  if (!isWordCharacter(c)) return false;
  if (i === 0) return true;
  const before = text.charAt(i - 1);
  if (!isWordCharacter(before)) return true;
  if (c < "A" || c > "Z") return false;
  if (before < "A" || before > "Z") return true;
  const next = text.charAt(i + 1);
  return next >= "a" && next <= "z";
};

/** A letter or digit in lower case. */
const lowerCharacter = (c: string): string => {
  total();
  requires(c.length === 1 && ((c >= "a" && c <= "z") || (c >= "A" && c <= "Z") || (c >= "0" && c <= "9")));
  ensures((r: string) => r.length === 1 && ((r >= "a" && r <= "z") || (r >= "0" && r <= "9")) && (r < "A" || r > "Z"));
  ensures((r: string) => r === c.toLowerCase());
  if (c >= "a" && c <= "z") return c.toLowerCase();
  if (c >= "A" && c <= "Z") return c.toLowerCase();
  return c.toLowerCase();
};

/** A letter or digit in upper case. */
const upperCharacter = (c: string): string => {
  total();
  requires(c.length === 1 && ((c >= "a" && c <= "z") || (c >= "A" && c <= "Z") || (c >= "0" && c <= "9")));
  ensures((r: string) => r.length === 1 && ((r >= "A" && r <= "Z") || (r >= "0" && r <= "9")));
  ensures((r: string) => r === c.toUpperCase());
  if (c >= "a" && c <= "z") return c.toUpperCase();
  if (c >= "A" && c <= "Z") return c.toUpperCase();
  return c.toUpperCase();
};

/** `text` and one more character: every character passes `test` if it did in `text` and the new one does. */
const addCharacter = (text: string, c: string, test: (c: string) => boolean): string => {
  total();
  requires(c.length === 1 && test(c) && forall(0, text.length, (i) => test(text.charAt(i))));
  ensures((r: string) => r === text + c && r.length === text.length + 1 && r.charAt(0) === (text === "" ? c : text.charAt(0)));
  ensures((r: string) => forall(0, r.length, (i) => test(r.charAt(i))));
  const r = text + c;
  assert(r.length === text.length + 1 && r.charAt(text.length) === c);
  assert(forall(0, text.length, (i) => r.charAt(i) === text.charAt(i)));
  return r;
};

/**
 * The words of `text` in small letters with `separator` in between. Only ASCII letters and digits count as parts of words.
 * @example joinWords("Hello big-World", " ")
 */
export const joinWords = (text: string, separator: string): string => {
  total();
  requires(separator.length === 1);
  ensures((r: string) => forall(0, r.length, (i) => (r.charAt(i) >= "a" && r.charAt(i) <= "z") || (r.charAt(i) >= "0" && r.charAt(i) <= "9") || r.charAt(i) === separator));
  let out = "";
  for (let i = 0; i < text.length; i++) {
    invariant(0 <= i && i <= text.length);
    invariant(forall(0, out.length, (k) => (out.charAt(k) >= "a" && out.charAt(k) <= "z") || (out.charAt(k) >= "0" && out.charAt(k) <= "9") || out.charAt(k) === separator));
    decreases(text.length - i);
    const c = text.charAt(i);
    if (isWordCharacter(c)) {
      if (out !== "" && startsWord(text, i)) out = addCharacter(out, separator, (x) => (x >= "a" && x <= "z") || (x >= "0" && x <= "9") || x === separator);
      out = addCharacter(out, lowerCharacter(c), (x) => (x >= "a" && x <= "z") || (x >= "0" && x <= "9") || x === separator);
    }
  }
  return out;
};

/**
 * The words of `text` in small letters, joined by "-".
 * @example kebabCase("backgroundColor")
 */
export const kebabCase = (text: string): string => {
  total();
  ensures((r: string) => forall(0, r.length, (i) => (r.charAt(i) >= "a" && r.charAt(i) <= "z") || (r.charAt(i) >= "0" && r.charAt(i) <= "9") || r.charAt(i) === "-"));
  return joinWords(text, "-");
};

/**
 * The words of `text` in small letters, joined by "_".
 * @example snakeCase("backgroundColor")
 */
export const snakeCase = (text: string): string => {
  total();
  ensures((r: string) => forall(0, r.length, (i) => (r.charAt(i) >= "a" && r.charAt(i) <= "z") || (r.charAt(i) >= "0" && r.charAt(i) <= "9") || r.charAt(i) === "_"));
  return joinWords(text, "_");
};

/**
 * The words of `text` written together, each but the first with a capital.
 * @example camelCase("background-color")
 */
export const camelCase = (text: string): string => {
  total();
  ensures((r: string) => forall(0, r.length, (i) => (r.charAt(i) >= "a" && r.charAt(i) <= "z") || (r.charAt(i) >= "A" && r.charAt(i) <= "Z") || (r.charAt(i) >= "0" && r.charAt(i) <= "9")));
  ensures((r: string) => implies(r !== "", r.charAt(0) < "A" || r.charAt(0) > "Z"));
  let out = "";
  for (let i = 0; i < text.length; i++) {
    invariant(0 <= i && i <= text.length);
    invariant(forall(0, out.length, (k) => (out.charAt(k) >= "a" && out.charAt(k) <= "z") || (out.charAt(k) >= "A" && out.charAt(k) <= "Z") || (out.charAt(k) >= "0" && out.charAt(k) <= "9")));
    invariant(implies(out !== "", out.charAt(0) < "A" || out.charAt(0) > "Z"));
    decreases(text.length - i);
    const c = text.charAt(i);
    if (isWordCharacter(c)) {
      const next = out !== "" && startsWord(text, i) ? upperCharacter(c) : lowerCharacter(c);
      out = addCharacter(out, next, (x) => (x >= "a" && x <= "z") || (x >= "A" && x <= "Z") || (x >= "0" && x <= "9"));
    }
  }
  return out;
};

/** `c` with a backslash in front if it means something in a regular expression. */
const escapedCharacter = (c: string): string => {
  spec();
  return c !== "" && "\\^$.*+?()[]{}|".includes(c) ? "\\" + c : c;
};

/** The first `n` characters of `text`, as `escapeRegExp` writes them. */
export const escapeRegExpTo = (text: string, n: int): string => {
  spec();
  decreases(n);
  return n <= 0 ? "" : escapeRegExpTo(text, n - 1) + escapedCharacter(text.charAt(n - 1));
};

/**
 * `text` with a backslash before each of `\ ^ $ . * + ? ( ) [ ] { } |`, so that a regular expression made from it looks
 * for the text itself. To use it inside `[…]`, escape `-` as well.
 * @example escapeRegExp("1.5 (new)")
 */
export const escapeRegExp = (text: string): string => {
  total();
  ensures((r: string) => r === escapeRegExpTo(text, text.length));
  let out = "";
  for (let i = 0; i < text.length; i++) {
    invariant(0 <= i && i <= text.length);
    invariant(out === escapeRegExpTo(text, i));
    decreases(text.length - i);
    const c = text.charAt(i);
    out = out + ("\\^$.*+?()[]{}|".includes(c) ? "\\" + c : c);
  }
  return out;
};

/**
 * `text` with the entities that `escape` writes turned back into characters. Others, such as `&nbsp;`, stay as they are.
 * @example unescape("&lt;b&gt; &amp;amp;")
 */
export const unescape = (text: string): string => {
  total();
  ensures((r: string) => r === text.replaceAll("&lt;", "<").replaceAll("&gt;", ">").replaceAll("&quot;", '"').replaceAll("&#39;", "'").replaceAll("&amp;", "&"));
  // `&amp;` comes last: otherwise `&amp;lt;` would become `<` and not `&lt;`.
  return text.replaceAll("&lt;", "<").replaceAll("&gt;", ">").replaceAll("&quot;", '"').replaceAll("&#39;", "'").replaceAll("&amp;", "&");
};

/** The letters from U+00C0 to U+017F that have one plain letter each, and those plain letters in the same order. */
const ACCENTED = "ÀÁÂÃÄÅÇÈÉÊËÌÍÎÏÐÑÒÓÔÕÖØÙÚÛÜÝàáâãäåçèéêëìíîïðñòóôõöøùúûüýÿĀāĂăĄąĆćĈĉĊċČčĎďĐđĒēĔĕĖėĘęĚěĜĝĞğĠġĢģĤĥĦħĨĩĪīĬĭĮįİıĴĵĶķĸĹĺĻļĽľĿŀŁłŃńŅņŇňŊŋŌōŎŏŐőŔŕŖŗŘřŚśŜŝŞşŠšŢţŤťŦŧŨũŪūŬŭŮůŰűŲųŴŵŶŷŸŹźŻżŽžſ";
const PLAIN = "AAAAAACEEEEIIIIDNOOOOOOUUUUYaaaaaaceeeeiiiidnoooooouuuuyyAaAaAaCcCcCcCcDdDdEeEeEeEeEeGgGgGgGgHhHhIiIiIiIiIiJjKkkLlLlLlLlLlNnNnNnNnOoOoOoRrRrRrSsSsSsSsTtTtTtUuUuUuUuUuUuWwYyYZzZzZzs";

/** `c` without its accent, or nothing if it is an accent of its own. */
const plainCharacter = (c: string): string => {
  spec();
  return (c >= "\u0300" && c <= "\u036f") || (c >= "\u20d0" && c <= "\u20ff") || (c >= "\ufe20" && c <= "\ufe2f") ? ""
    : c === "Æ" ? "Ae" : c === "Þ" ? "Th" : c === "ß" ? "ss" : c === "æ" ? "ae" : c === "þ" ? "th" : c === "Ĳ" ? "IJ" : c === "ĳ" ? "ij" : c === "ŉ" ? "'n" : c === "Œ" ? "Oe" : c === "œ" ? "oe" :
    c !== "" && ACCENTED.includes(c) ? PLAIN.charAt(ACCENTED.indexOf(c)) : c;
};

/** `plainCharacter` for code, proved once so that `deburr` need not look inside. */
const withoutAccent = (c: string): string => {
  total();
  ensures((r: string) => r === plainCharacter(c));
  return (c >= "\u0300" && c <= "\u036f") || (c >= "\u20d0" && c <= "\u20ff") || (c >= "\ufe20" && c <= "\ufe2f") ? ""
    : c === "Æ" ? "Ae" : c === "Þ" ? "Th" : c === "ß" ? "ss" : c === "æ" ? "ae" : c === "þ" ? "th" : c === "Ĳ" ? "IJ" : c === "ĳ" ? "ij" : c === "ŉ" ? "'n" : c === "Œ" ? "Oe" : c === "œ" ? "oe" :
    c !== "" && ACCENTED.includes(c) ? PLAIN.charAt(ACCENTED.indexOf(c)) : c;
};

/** The first `n` characters of `text`, as `deburr` writes them. */
export const deburrTo = (text: string, n: int): string => {
  spec();
  decreases(n);
  return n <= 0 ? "" : deburrTo(text, n - 1) + plainCharacter(text.charAt(n - 1));
};

/**
 * `text` with plain letters in place of accented Latin ones, and without separate accents. Other scripts stay as they are.
 * @example deburr("Crème brûlée, Straße")
 */
export const deburr = (text: string): string => {
  total();
  ensures((r: string) => r === deburrTo(text, text.length));
  let out = "";
  for (let i = 0; i < text.length; i++) {
    invariant(0 <= i && i <= text.length);
    invariant(out === deburrTo(text, i));
    decreases(text.length - i);
    out = out + withoutAccent(text.charAt(i));
  }
  return out;
};

/**
 * The words of `text`, each with a capital first letter, with spaces in between. The other letters keep their case.
 * Only ASCII letters and digits count as parts of words, so use `deburr` first if there may be accents.
 * @example startCase("backgroundColor-v2")
 */
export const startCase = (text: string): string => {
  total();
  ensures((r: string) => forall(0, r.length, (i) => (r.charAt(i) >= "a" && r.charAt(i) <= "z") || (r.charAt(i) >= "A" && r.charAt(i) <= "Z") || (r.charAt(i) >= "0" && r.charAt(i) <= "9") || r.charAt(i) === " "));
  ensures((r: string) => implies(r !== "", (r.charAt(0) >= "A" && r.charAt(0) <= "Z") || (r.charAt(0) >= "0" && r.charAt(0) <= "9")));
  let out = "";
  for (let i = 0; i < text.length; i++) {
    invariant(0 <= i && i <= text.length);
    invariant(forall(0, out.length, (k) => (out.charAt(k) >= "a" && out.charAt(k) <= "z") || (out.charAt(k) >= "A" && out.charAt(k) <= "Z") || (out.charAt(k) >= "0" && out.charAt(k) <= "9") || out.charAt(k) === " "));
    invariant(implies(out !== "", (out.charAt(0) >= "A" && out.charAt(0) <= "Z") || (out.charAt(0) >= "0" && out.charAt(0) <= "9")));
    decreases(text.length - i);
    const c = text.charAt(i);
    if (isWordCharacter(c)) {
      const first = out === "" || startsWord(text, i);
      if (out !== "" && first) out = addCharacter(out, " ", (x) => (x >= "a" && x <= "z") || (x >= "A" && x <= "Z") || (x >= "0" && x <= "9") || x === " ");
      out = addCharacter(out, first ? upperCharacter(c) : c, (x) => (x >= "a" && x <= "z") || (x >= "A" && x <= "Z") || (x >= "0" && x <= "9") || x === " ");
    }
  }
  return out;
};
