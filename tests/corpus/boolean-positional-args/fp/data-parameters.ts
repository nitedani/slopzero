declare function stringify(value: unknown, pretty: unknown): string
function show(value: unknown, options: unknown) {
  return JSON.stringify([value, options])
}
export const a = show(true, true)
export const b = stringify(true, true)
