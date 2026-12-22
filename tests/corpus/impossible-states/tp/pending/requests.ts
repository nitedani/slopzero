const pending = new Map<string, Promise<string>>()
// ^ module-state

export function ask(key: string, send: () => Promise<string>): Promise<string> {
  const sending = send().finally(() => {
    pending.delete(key)
  })
  pending.set(key, sending)
  // ^ impossible-states
  return sending
}
