import type { Obligation } from "./vcgen.ts";

/** What usually fixes a goal of this kind, without weakening the contract. */
const FAILED: Record<string, string> = {
  overflow: "Keep the result within Number.MAX_SAFE_INTEGER: check the inputs first, or bound the running value with an invariant. Use requires only if every caller can promise it.",
  bounds: "Check the index before using it, or add an invariant that keeps it between 0 and the length.",
  divisor: "Handle zero before dividing. Use requires only if every caller can promise it.",
  precondition: "Check the condition before this call, or prove it first with assert.",
  type: "Test for null, undefined or the other types before using the value.",
  invariant: "Either the code breaks this fact, or another invariant is needed to show that it is kept.",
  decreases: "Pick a whole number that falls on every pass and never goes below 0, such as the items left.",
  alias: "Pass a copy, such as xs.slice(), so that a change to one argument cannot affect another.",
  argument: "Rule this value out before the call. Use requires only if every caller can promise it.",
  key: "Check Object.hasOwn(object, key) first. Without that, a key such as \"toString\" finds something that was never put there. A Map does not have this problem.",
  length: "Bound the number of items added, for example with an invariant that ties the length to the loop position.",
  throw: "Rule this case out first, catch it with try and catch, or say when this function throws with throws(…).",
  throws: "throws(…) must hold exactly when the function throws. Correct the check in the code, or the condition if it describes something else.",
  override: "A method that replaces another must accept every call the original accepts and promise at least as much.",
  trivial: "Say what the result is, for example how it relates to the inputs.",
  vacuous: "Fix the requires clauses: no input satisfies all of them.",
};

export const hintFor = (o: Pick<Obligation, "kind" | "summarized">, status: "failed" | "unknown"): string => {
  if (status === "unknown") return "The solver could not decide. Add assert(...) steps that lead to this fact, simplify it, or raise --timeout.";
  if ((o.kind === "ensures" || o.kind === "assert") && o.summarized) {
    return "Only invariants and the contracts of called functions are known here. If the code is right, one of those needs to say more.";
  }
  if (o.kind === "ensures") return "These inputs break the promise. Fix the code; change the contract only if the promise itself is wrong.";
  return FAILED[o.kind] ?? "Check the values shown and correct the code.";
};
