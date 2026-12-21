export function expand(items: ('all' | 'other' | Set<string>)[]) {
  if (items.includes('all')) return []
  return items.flatMap(item => [...item])
  // ^ misused-spread
}
export function changed(items: ('all' | Set<string>)[]) {
  if (items.includes('all')) return []
  items.push('all')
  // ^ param-mutation
  return items.flatMap(item => [...item])
  // ^ misused-spread
}
