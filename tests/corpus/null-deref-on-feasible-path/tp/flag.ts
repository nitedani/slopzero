export function next(value: number, done: boolean): number {
  const waiting = done ? null : { step: value }
  const goesOn = waiting === null
  return goesOn ? waiting.step : 0
  // ^ null-deref-on-feasible-path
}
