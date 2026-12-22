import { useWaiting } from './hooks'

export function renderLogs(): string {
  return `waiting:${useWaiting()}`
}
