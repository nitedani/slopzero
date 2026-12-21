export function returnsResolver(): Promise<number> {
  return new Promise<number>(resolve => resolve)
  // ^ unsettled-promise promise-executor-return
}
