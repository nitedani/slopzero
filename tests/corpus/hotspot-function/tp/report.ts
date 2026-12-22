export function report(kind: string, count: number, raw: string) {
  // ^ hotspot-function
  if (kind == 'a') count += 1
  // ^ loose-equality
  if (count != 3) count += 2
  // ^ loose-equality
  const parsed = JSON.parse(raw) as { id: string }
  // ^ unvalidated-parse
  const cast1 = parsed as unknown as string
  // ^ double-cast
  const cast2 = raw as unknown as number
  // ^ double-cast
  return [cast1, cast2, count]
}
