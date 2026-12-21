class Base { x = 1 }
class Point extends Base {}
class Plain extends Base {}
class Box<T> { constructor(readonly value: T) {} }

declare const either: Point | Plain
export const point: Point = either
// ^ non-instance-assignment
export const wrapped: Box<Point> = new Box(new Plain())
// ^ non-instance-assignment
export const both: Point & Plain = new Point()
// ^ non-instance-assignment
class Other { x = 1 }
class Sibling extends Base implements Other {}
export const sibling: Point = new Sibling()
// ^ non-instance-assignment
