import { ensures, type int, requires, total } from "tsproof";

export interface Account {
  readonly id: int;
  readonly balance: int;
}

export const withdraw = (account: Account, amount: int): Account => {
  total();
  requires(amount > 0 && amount <= account.balance);
  ensures((r: Account) => r.balance === account.balance - amount);
  ensures((r: Account) => r.balance >= 0 && r.id === account.id);
  return { ...account, balance: account.balance - amount };
};

export const deposit = (account: Account, amount: int): Account => {
  total();
  requires(amount > 0 && account.balance >= 0);
  requires(account.balance + amount <= Number.MAX_SAFE_INTEGER);
  ensures((r: Account) => r.balance === account.balance + amount && r.id === account.id);
  return { ...account, balance: account.balance + amount };
};

/** Moving money never creates or destroys it. */
export const transfer = (from: Account, to: Account, amount: int): { from: Account; to: Account } => {
  total();
  requires(amount > 0 && amount <= from.balance);
  requires(to.balance >= 0 && to.balance + amount <= Number.MAX_SAFE_INTEGER);
  ensures((r: { from: Account; to: Account }) => r.from.balance + r.to.balance === from.balance + to.balance);
  return { from: withdraw(from, amount), to: deposit(to, amount) };
};
