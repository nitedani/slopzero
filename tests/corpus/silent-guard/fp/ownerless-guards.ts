export type Tree = { value: number; next?: Tree }
export function sum(tree: Tree | undefined): number {
  if (!tree) return 0
  return tree.value + sum(tree.next)
}
export function visit(tree: Tree | undefined, seen: number[]) {
  if (!tree) return
  seen.push(tree.value)
  visit(tree.next, seen)
}
export function bind(target: EventTarget) {
  function onKey(event?: Event) {
    if (!event) return
    console.warn(event.type)
  }
  target.addEventListener('keydown', onKey)
}
export function find(name: string | undefined): string | null {
  if (!name) return null
  return name.trim()
}
let pending: number | null = null
// ^ module-state
export function flush(send: (value: number) => void) {
  if (pending === null) return
  send(pending)
  pending = null
}
export function queue(value: number) {
  pending = value
}
