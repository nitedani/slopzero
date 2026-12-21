class Point {
  x = 1
}
declare function plain(): { x: number }
export const origin: Point = plain()
// ^ non-instance-assignment
