import { decreases, ensures, forall, fresh, type int, invariant, modifies, old, requires, sameItems, total } from "tsproof";

/** Sorts in place by insertion. The items are the original ones, each as often as before. */
export const sort = (xs: int[]): void => {
  total();
  modifies(xs);
  ensures(() => sameItems(xs, old(xs)));
  ensures(() => forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! <= xs[j]!)));
  for (let end = 1; end < xs.length; end++) {
    invariant(1 <= end && sameItems(xs, old(xs)));
    invariant(forall(0, end, (j) => j >= xs.length || forall(0, j, (i) => xs[i]! <= xs[j]!)));
    decreases(xs.length - end);
    let at = end;
    while (at > 0 && xs[at - 1]! > xs[at]!) {
      invariant(0 <= at && at <= end && sameItems(xs, old(xs)));
      // Sorted, apart from the item still moving left.
      invariant(forall(0, end + 1, (j) => j === at || forall(0, j, (i) => i === at || xs[i]! <= xs[j]!)));
      invariant(forall(at + 1, end + 1, (j) => xs[at]! <= xs[j]!));
      decreases(at);
      const left = xs[at - 1]!;
      xs[at - 1] = xs[at]!;
      xs[at] = left;
      at--;
    }
  }
};

/** A new array with the items in the opposite order. */
export const reversed = (xs: readonly int[]): int[] => {
  total();
  fresh();
  ensures((r: int[]) => r.length === xs.length && forall(0, xs.length, (i) => r[i]! === xs[xs.length - 1 - i]!));
  const out: int[] = [];
  for (let i = xs.length; i > 0; i--) {
    invariant(0 <= i && i <= xs.length && out.length === xs.length - i);
    invariant(forall(0, out.length, (k) => out[k]! === xs[xs.length - 1 - k]!));
    decreases(i);
    out.push(xs[i - 1]!);
  }
  return out;
};

export interface Wallet {
  readonly owner: string;
  coins: int;
}

/** The two wallets must be different objects, and every caller has to show that. */
export const pay = (from: Wallet, to: Wallet, amount: int): void => {
  total();
  modifies(from, to);
  requires(amount > 0 && amount <= from.coins);
  requires(to.coins >= 0 && to.coins + amount <= Number.MAX_SAFE_INTEGER);
  ensures(() => from.coins === old(from.coins) - amount && to.coins === old(to.coins) + amount);
  from.coins -= amount;
  to.coins += amount;
};
