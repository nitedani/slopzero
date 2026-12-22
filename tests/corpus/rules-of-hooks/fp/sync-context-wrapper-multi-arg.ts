import { useContext } from 'react'

declare function restoreContext<T>(ctx: Record<string, unknown>, fn: () => T): T
declare function isAsyncMode(): boolean
declare function useData_(key: string): string
declare const Context: React.Context<string>

export function useData(key: string): string {
  if (!isAsyncMode()) {
    const context = useContext(Context)
    return restoreContext({ current: context }, () => useData_(key))
  }
  return useData_(key)
}
