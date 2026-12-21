export function deepMerge(source: Record<string, unknown>, patch: Record<string, unknown>): Record<string, unknown> {
  const next: Record<string, unknown> = { ...source }
  for (const key in patch) {
    next[key] = typeof patch[key] === 'object' ? deepMerge(next[key] as Record<string, unknown>, patch[key] as Record<string, unknown>) : patch[key]
    // ^ prototype-pollution-key unsafe-type-assertion unsafe-type-assertion
  }
  return next
}
