export function withUpdates(current: Record<string, unknown>, updates: Record<string, unknown>): Record<string, unknown> {
  const next: Record<string, unknown> = { ...current }
  for (const key in updates) {
    next[key] = updates[key]
  }
  return next
}
