export class Point {
  constructor(readonly x: number) {}
}

function makePlain(): { x: number } {
  return { x: 0 }
}

export const origin: Point = makePlain()
// ^ non-instance-assignment
