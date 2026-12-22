interface Circle {
  radius: number
}
interface Square {
  side: number
}
interface Triangle {
  base: number
  height: number
}
export function area(shape: Circle | Square | Triangle) {
  if ('radius' in shape) return Math.PI * shape.radius ** 2
  // ^ in-narrowing
  if ('side' in shape) return shape.side ** 2
  // ^ in-narrowing
  return (shape.base * shape.height) / 2
}
