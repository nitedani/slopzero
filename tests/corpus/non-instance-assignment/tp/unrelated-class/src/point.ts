export class Point {
  constructor(readonly x: number) {}
}

class FakePoint {
  constructor(readonly x: number) {}
}

export const origin: Point = new FakePoint(0)
// ^ non-instance-assignment
