export interface Config { get: string }
export function lookup(map: Map<number, string>) {
  const run = map.get
  // ^ unbound-method
  return run(1)
}
export function year(date: Date) {
  const read = date.getFullYear
  // ^ unbound-method
  return read()
}
export function wrongReceiver(map: Map<string, number>, key: string) {
  const get = map.get
  // ^ unbound-method
  return get.call(null, key)
}
