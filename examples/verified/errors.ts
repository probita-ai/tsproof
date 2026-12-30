// A function that throws on bad input, and a caller that catches it.
import { ensures, type int, requires, throws, total } from "tsproof";

export const withdraw = (balance: int, amount: int): int => {
  total();
  requires(balance >= 0);
  throws(amount <= 0 || amount > balance);
  ensures((r: int) => r === balance - amount && r >= 0);
  if (amount <= 0 || amount > balance) throw new RangeError("cannot withdraw this much");
  return balance - amount;
};

export const tryWithdraw = (balance: int, amount: int): int => {
  total();
  requires(balance >= 0);
  ensures((r: int) => r === (0 < amount && amount <= balance ? balance - amount : balance));
  try { return withdraw(balance, amount); } catch { return balance; }
};
