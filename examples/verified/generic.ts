// Generic functions: proved once, for every type.
import { ensures, exists, forall, index, type int, invariant, requires, total } from "tsproof";

interface Product { name: string; price: int }

/** The first item that passes `test`, or `otherwise`. In a contract, `===` on a `T` means "the same value". */
export const firstOr = <T>(xs: readonly T[], test: (x: T) => boolean, otherwise: T): T => {
  total();
  ensures((r: T) => exists(0, xs.length, (i) => r === xs[i]! && test(r)) || (r === otherwise && forall(0, xs.length, (i) => !test(xs[i]!))));
  for (const x of xs) {
    invariant(forall(0, index(), (i) => !test(xs[i]!)));
    if (test(x)) return x;
  }
  return otherwise;
};

/** Each call gets the contract with its own type filled in, so this knows about prices. */
export const affordable = (products: readonly Product[], budget: int): Product => {
  total();
  requires(budget >= 0);
  ensures((r: Product) => r.price <= budget);
  return firstOr(products, (p) => p.price <= budget, { name: "nothing", price: 0 });
};
