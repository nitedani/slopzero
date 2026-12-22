function kind(event: { kind: string }): string {
  return event.kind
  // ^ null-deref-on-feasible-path
}

function prefix(events: readonly { kind: string }[], count: number): string[] {
  const end = Math.max(0, Math.min(count, events.length))
  const result: string[] = []
  for (let at = 0; at <= end; at++) result.push(kind(events[at]))
  return result
}

export const empty = prefix([], 1)
