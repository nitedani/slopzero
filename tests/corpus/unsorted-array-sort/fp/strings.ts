declare function valuesToSort(): string[] | [string, string]
export function order() {
  const values = valuesToSort()
  return values.sort()
}
export function nonEmpty(values: (string | null)[]) {
  return values.filter(Boolean).sort()
}
