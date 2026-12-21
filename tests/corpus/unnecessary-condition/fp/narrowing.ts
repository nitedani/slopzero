declare global {
  var cache: Record<string, unknown>
  interface ErrorConstructor {
    captureStackTrace(error: Error): void
  }
}
globalThis.cache = globalThis.cache || {}
export function report(error: Error) {
  Error.captureStackTrace?.(error)
}
export function lookup(value: string | { key: string }) {
  if (typeof value === 'object' && value) return value.key
  return value
}
export function read(values: string[]) {
  const [left, right] = [values[0], values[1]]
  if (left === undefined || right === undefined) return null
  return left + right
}
