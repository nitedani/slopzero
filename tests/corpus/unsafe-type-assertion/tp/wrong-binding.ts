export function lookup(x: unknown, extra: unknown) {
  if (typeof extra === 'object' && extra !== null) return x as Record<string, unknown>
  // ^ unsafe-type-assertion
  return {}
}
export function nullable(x: unknown) {
  if (typeof x === 'object') return x as Record<string, unknown>
  // ^ unsafe-type-assertion
  return {}
}
export function replaced(x: unknown, replacement: unknown) {
  if (typeof x !== 'object' || x === null) return {}
  x = replacement
  return x as Record<string, unknown>
  // ^ unsafe-type-assertion
}
