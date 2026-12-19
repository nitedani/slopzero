import type { Config } from './index'

export function loadC(raw: string) {
  const config = JSON.parse(raw) as unknown as Config
  // ^ double-cast unvalidated-parse
  return config
}
