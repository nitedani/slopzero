import { useContext } from 'react'

declare const mode: 'a' | 'b'
declare function restoreContext<T>(fn: () => T): T
declare const Ctx: React.Context<string>

function useData_(): string {
  return useContext(Ctx)
}

export function useData(): string {
  if (mode === 'a') {
    return restoreContext(() => useData_())
  }
  return useData_()
}
