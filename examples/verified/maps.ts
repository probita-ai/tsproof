// Lookups, counting and removing duplicates with Map and Set.
import { ensures, exists, forall, fresh, implies, index, type int, invariant, modifies, old, requires, total } from "tsproof";

/** How often each word occurs. */
export const countWords = (words: readonly string[]): Map<string, int> => {
  total();
  fresh();
  ensures((r: Map<string, int>) => forall(0, words.length, (i) => r.has(words[i]!)));
  ensures((r: Map<string, int>) => forall(r, (word) => 1 <= r.get(word)! && r.get(word)! <= words.length));
  const counts = new Map<string, int>();
  for (const word of words) {
    invariant(forall(0, index(), (i) => counts.has(words[i]!)));
    invariant(forall(counts, (w) => 1 <= counts.get(w)! && counts.get(w)! <= index()));
    counts.set(word, (counts.get(word) ?? 0) + 1);
  }
  return counts;
};

/** Each item once. */
export const distinct = (xs: readonly int[]): int[] => {
  total();
  fresh();
  ensures((r: int[]) => forall(0, r.length, (i) => forall(0, i, (j) => r[i]! !== r[j]!)));
  ensures((r: int[]) => forall(0, xs.length, (i) => exists(0, r.length, (j) => r[j]! === xs[i]!)));
  ensures((r: int[]) => forall(0, r.length, (j) => exists(0, xs.length, (i) => r[j]! === xs[i]!)));
  return [...new Set(xs)];
};

/** Changes one price and leaves the others alone. */
export const reprice = (prices: Map<string, int>, item: string, price: int): void => {
  total();
  modifies(prices);
  requires(price > 0 && prices.has(item));
  ensures(() => prices.get(item) === price && prices.size === old(prices).size);
  ensures(() => forall(prices, (k) => old(prices).has(k) && implies(k !== item, prices.get(k) === old(prices).get(k))));
  prices.set(item, price);
};
