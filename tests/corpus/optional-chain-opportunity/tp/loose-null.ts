type Entry = { last: string | null }

export function lastOf(entry: Entry | null) {
  if (entry === null || entry.last == null) return 'none'
  // ^ optional-chain-opportunity
  return entry.last
}
