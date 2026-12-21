import { createContext, useContext } from 'react'

const Context = createContext<string | undefined>(undefined)

export function useSetting(): string | undefined {
  const value = useContext(Context)
  return value?.trim()
}

export function onData(): string | undefined {
  const setting = useSetting()
  // ^ rules-of-hooks
  return setting?.toUpperCase()
}
