export function safeAccesses(
  map: Map<string, number>,
  items: string[],
  text: string,
  useLayoutEffect: (fn: () => void) => void,
  ref: { current: HTMLDivElement | null },
) {
  let sum = 0
  for (const k of [...map.keys()].sort()) {
    sum += map.get(k)!
  }
  const nonEmpty = [items[0] ?? 'a']
  const last = nonEmpty.at(-1)!
  const fallback = items.find((x) => x === 'z') ?? items[0]!
  const parts = text.split('/').at(-1)!
  for (const match of text.matchAll(/(\d+)/g)) {
    sum += Number(match[1]!)
  }
  useLayoutEffect(() => {
    sum += ref.current!.clientWidth
  })
  return { sum, last, fallback, parts }
}
