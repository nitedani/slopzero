const cache = new Map<string, string>()
let nextSessionId = 0

const lookup = new Map<string, number>()
;['a', 'b'].forEach((item, i) => {
  lookup.set(item, i)
})

export function resolveEntry(key: string): string {
  const existing = cache.get(key)
  if (existing !== undefined) return existing
  const created = `${key}-${++nextSessionId}-${lookup.get(key) ?? 0}`
  cache.set(key, created)
  return created
}

export function clearCache(): void {
  cache.clear()
}
