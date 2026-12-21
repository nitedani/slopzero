class Point { x = 1 }
class Pixel extends Point {}
class Marker implements Point { x = 2 }
class Box<T> { constructor(readonly value: T) {} }

declare const either: Pixel | Marker
export const point: Point = either
export const wrapped: Box<Point> = new Box(new Marker())
