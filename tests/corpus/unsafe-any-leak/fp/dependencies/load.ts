import { env } from './env'
declare function configure(mode: string): void
export function load() {
  const options = { ...env }
  configure(options.MODE)
  return options
}
