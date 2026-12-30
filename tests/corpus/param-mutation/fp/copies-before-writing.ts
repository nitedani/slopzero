export function readList(value: unknown[], read: (element: unknown) => unknown): unknown[] {
  let output = value
  for (const [i, element] of value.entries()) {
    const now = read(element)
    if (Object.is(now, element)) continue
    if (output === value) output = [...value]
    output[i] = now
  }
  return output
}
export function checkList(value: unknown[]): boolean {
  return readList(value, (element) => element ?? null).length > 0
}
