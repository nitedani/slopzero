export function expand(items: ('all' | 'other' | Set<string>)[]) {
  if (items.includes('all')) return []
  if (items.includes('other')) return []
  return items.flatMap(item => [...item])
}
