export function next(value: number, done: boolean, changed: (n: number) => string[]): number {
  const waiting = done ? null : { step: value }
  const goesOn = waiting !== null && changed(waiting.step).every(item => changed(waiting.step).includes(item))
  return goesOn ? waiting.step : 0
}
