export function reason(notPossibleReason: string | null, fallback: string) {
  if (!notPossibleReason) return fallback
  return notPossibleReason
}
export function first(noMatch: string[] | undefined) {
  return !noMatch ? 0 : noMatch.length
}
