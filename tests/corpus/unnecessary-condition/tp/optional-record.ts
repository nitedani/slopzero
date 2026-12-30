export function slugOf(entry: Record<string, string>) {
  return entry?.['slug']
  // ^ unnecessary-condition
}
