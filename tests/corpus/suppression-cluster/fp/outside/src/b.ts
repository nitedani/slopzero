import { openStore } from 'kv-store'

export function readB(key: string) {
  // @ts-expect-error the store's types lag behind
  const raw = openStore().getAll(key)
  const all = (openStore() as any).keys()
  // ^ double-cast unsafe-any-leak unsafe-any-leak unsafe-any-leak
  return [raw, all]
}
