// Keep `text` no longer than `limit` characters.
// Returns true when the branch was renamed or the file was changed by hand.
export function clamp(text: string, limit: number): string {
  return text.slice(0, limit)
}
