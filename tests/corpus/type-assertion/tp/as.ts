export function widen(port: 8080) {
  return port as number
  // ^ type-assertion
}
export function other(value: unknown, values: unknown) {
  if (typeof values === 'object') return value as Record<string, unknown>
  // ^ type-assertion
  return undefined
}
