export function labels(record: Record<'name' | 'id', number>) {
  return Object.keys(record) as 'name'[]
  // ^ unsafe-type-assertion
}
export function lookup(root: { querySelector(name: string): unknown }) {
  return root.querySelector('.item') as HTMLElement
  // ^ unsafe-type-assertion
}
