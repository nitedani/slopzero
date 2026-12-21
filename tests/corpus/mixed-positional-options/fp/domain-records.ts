interface Entry {
  kind: string
  id: number
}
type Asked = { now: number; found: boolean }
export function describe({ kind, id }: Entry, label: string) {
  return `${label}:${kind}:${id}`
}
export function answer(prefix: string, { now, found }: Asked, suffix: string) {
  return `${prefix}${now}${found}${suffix}`
}
