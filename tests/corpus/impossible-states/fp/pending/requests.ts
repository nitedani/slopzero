const pending = new Map<string, Promise<string>>()
// ^ module-state

export function ask(key: string, send: () => Promise<string>): Promise<string> {
  const sending = send().finally(() => {
    if (pending.get(key) === sending) pending.delete(key)
  })
  pending.set(key, sending)
  return sending
}
