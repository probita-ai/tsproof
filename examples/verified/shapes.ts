import { ensures, implies, type int, requires, total } from "tsproof";

export type Shape = { kind: "square"; side: int } | { kind: "rectangle"; width: int; height: int };

export const area = (s: Shape): int => {
  total();
  requires(s.kind !== "square" || (s.side >= 0 && s.side <= 1_000_000));
  requires(s.kind !== "rectangle" || (s.width >= 0 && s.width <= 1_000_000 && s.height >= 0 && s.height <= 1_000_000));
  ensures((r: int) => r >= 0);
  ensures((r: int) => s.kind !== "square" || r === s.side * s.side);
  ensures((r: int) => s.kind !== "rectangle" || r === s.width * s.height);
  switch (s.kind) {
    case "square":
      return s.side * s.side;
    case "rectangle":
      return s.width * s.height;
  }
};

export interface User {
  readonly name: string;
  readonly nickname?: string;
}

export const greeting = (user: User): string => {
  total();
  ensures((r: string) => r.startsWith("Hello, "));
  ensures((r: string) => implies(user.nickname === undefined, r === "Hello, " + user.name));
  return `Hello, ${user.nickname ?? user.name}`;
};

export class Range {
  readonly start: int;
  readonly end: int;

  constructor(start: int, end: int) {
    this.start = start;
    this.end = end;
  }

  contains(x: int): boolean {
    total();
    ensures((r: boolean) => r === (this.start <= x && x < this.end));
    return this.start <= x && x < this.end;
  }
}
