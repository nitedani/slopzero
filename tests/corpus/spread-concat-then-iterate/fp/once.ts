export function evens(a: number[], b: number[]): number[] {
  return [...a, ...b].filter(n => n % 2 === 0)
}
