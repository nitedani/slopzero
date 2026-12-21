declare function invariant(condition: unknown): void

export function title(tags: Map<string, string>, key: string) {
  if (tags.has(key)) return tags.get(key)!.trim()
  return key
}
export function upper(box: { value?: string }) {
  invariant(box.value)
  return box.value!.toUpperCase()
}
