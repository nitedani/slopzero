declare function fetchAccount(key: string): Promise<string>

const TTL_MS = 60_000
const accounts = new Map<string, { at: number; value: string }>()
// ^ module-state

export async function getAccount(key: string): Promise<string> {
  const hit = accounts.get(key)
  if (hit && Date.now() - hit.at < TTL_MS) {
    return hit.value
  }
  const value = await fetchAccount(key)
  accounts.set(key, { at: Date.now(), value })
  return value
}
