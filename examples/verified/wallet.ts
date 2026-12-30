// A class whose constructor has a contract, so callers know what a new object holds.
import { ensures, type int, modifies, old, requires, total } from "tsproof";

export class Wallet {
  readonly limit: int;

  constructor(public coins: int) {
    total();
    requires(0 <= coins && coins <= 1000);
    ensures(() => this.coins === coins && this.limit === 1000);
    this.limit = 1000;
  }

  add(amount: int): void {
    total();
    modifies(this);
    requires(amount >= 0 && 0 <= this.coins && this.coins + amount <= this.limit);
    ensures(() => this.coins === old(this.coins) + amount);
    this.coins += amount;
  }
}

export const saved = (): int => {
  total();
  ensures((r: int) => r === 30);
  const wallet = new Wallet(10);
  wallet.add(20);
  return wallet.coins;
};
