export function lookup(x: unknown) {
  if (typeof x !== 'object' || x === null) return {}
  return x as Record<string, unknown>
}
