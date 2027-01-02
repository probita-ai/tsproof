// Functions that return functions, with and without something that they keep between calls.
import { calls, ensures, forall, implies, type int, invariant, old, requires, total } from "tsproof";

/** A test for a minimum. It keeps nothing that changes, so it can be used like any other function. */
export const atLeast = (limit: int): ((x: int) => boolean) => {
  total();
  return (x: int): boolean => {
    total();
    ensures((r: boolean) => r === (x >= limit));
    return x >= limit;
  };
};

export const allAdults = (ages: readonly int[]): boolean => {
  total();
  ensures((r: boolean) => r === forall(0, ages.length, (i) => ages[i]! >= 18));
  const adult = atLeast(18);
  return ages.every((age) => adult(age));
};

/** Gives ticket numbers from `first` on. The last one, 1000, is given to everyone who comes too late. */
export const ticketsFrom = (first: int): (() => int) => {
  total();
  requires(0 <= first && first < 1000);
  ensures(() => next === first);
  let next = first;
  return (): int => {
    total();
    invariant(0 <= next && next <= 1000);
    ensures((r: int) => r === old(next) && next === Math.min(old(next) + 1, 1000));
    const ticket = next;
    if (next < 1000) next++;
    return ticket;
  };
};

export const second = (): int => {
  total();
  ensures((r: int) => r === 8);
  const take = ticketsFrom(7);
  const a = take();
  const b = take();
  return b;
};

/** Says yes `most` times, and no after that. */
export const limited = (most: int): (() => boolean) => {
  total();
  requires(most >= 0);
  ensures(() => left === most);
  let left = most;
  return (): boolean => {
    total();
    invariant(left >= 0);
    ensures((r: boolean) => r === (old(left) > 0));
    ensures(() => left === (old(left) > 0 ? old(left) - 1 : 0));
    if (left === 0) return false;
    left--;
    return true;
  };
};

/** Works out a slow result when it is first needed, and never twice. */
export const lazily = (work: () => int): (() => int) => {
  total();
  ensures(() => !done && calls(work) === 0);
  let done = false;
  let result = 0;
  return (): int => {
    total();
    invariant(calls(work) === (done ? 1 : 0) && implies(done, result === work()));
    ensures((r: int) => r === work() && calls(work) === 1);
    if (!done) {
      result = work();
      done = true;
    }
    return result;
  };
};
