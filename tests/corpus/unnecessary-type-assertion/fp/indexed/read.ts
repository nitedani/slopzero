export const first = (text: string) => text.split(';', 1)[0]!
export const arg = (args: string[]) => args[0]!
// ^ non-null-assertion
declare function assert(condition: boolean): asserts condition
export function unreachable() {
  assert(false as boolean)
  // ^ type-assertion
}
const timeoutDefault = 100
export function delay(timeout = timeoutDefault as number | null) {
// ^ type-assertion
  return timeout
}
