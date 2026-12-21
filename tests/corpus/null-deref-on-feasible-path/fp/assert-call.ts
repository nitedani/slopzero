function assert(value: unknown, message: string): asserts value {
  if (!value) throw new Error(message)
}

export function title(items: Array<{ name: string } | undefined>, i: number): string {
  const item = items[i]
  assert(item, 'missing item')
  return item.name
}
