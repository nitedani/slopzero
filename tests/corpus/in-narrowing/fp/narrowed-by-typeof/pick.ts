import type { Loading } from './loading'

interface Fallback {
  Loading?: unknown
  Error?: unknown
}
export function pick(options: Loading | Fallback | undefined) {
  if (options && typeof options === 'object' && 'Loading' in options) return options.Loading
  return undefined
}
