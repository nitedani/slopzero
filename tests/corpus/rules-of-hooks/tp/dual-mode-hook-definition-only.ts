import { createContext, useContext } from 'react'

const Context = createContext<string | undefined>(undefined)

export function useSetting(explicit?: string): string | undefined {
  if (explicit !== undefined) return explicit
  return useContext(Context)
  // ^ rules-of-hooks
}

export function onData(): string | undefined {
  return useSetting('fixed')
}
