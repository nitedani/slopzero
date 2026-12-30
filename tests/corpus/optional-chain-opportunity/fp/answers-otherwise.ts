type Entry = { last: string | null; uploads: { isDraining: boolean } | null }

export function lastOf(entry: Entry | null) {
  if (entry === null || entry.last === null) return 'none'
  return entry.last
}
export function stateOf(entry: Entry | undefined) {
  if (entry === undefined || entry.uploads?.isDraining) return 'over'
  return 'open'
}
