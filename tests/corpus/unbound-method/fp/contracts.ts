interface BridgeBrowserDeps {
  sleep(ms: number): Promise<void>
}
export function delay(deps: BridgeBrowserDeps) {
  return deps.sleep
}
export function link(named: { open(): void }) {
  return { open: named.open }
}
export function available(controller: AbortController) {
  return controller.abort ? 'yes' : 'no'
}
export function describe(map: Map<string, number>) {
  const has = map.has
  return typeof has
}
export function read(object: object, key: string) {
  const descriptor = Object.getOwnPropertyDescriptor(object, key)
  if (!descriptor) return undefined
  const get = descriptor.get
  const value: unknown = get ? get.call(object) : undefined
  return value
}
