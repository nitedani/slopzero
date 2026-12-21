declare function isReady(n: number): Promise<boolean>

export function run(n: number) {
  if (isReady(n)) {
  // ^ misused-promise unnecessary-condition
    return 1
  }
  return 0
}
