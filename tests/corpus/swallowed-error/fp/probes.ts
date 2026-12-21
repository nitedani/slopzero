import { statSync } from 'node:fs'

export function parseJson(text: string) {
  try {
    return JSON.parse(text) as unknown
  } catch (error) {
    return null
  }
}
export function isDirectory(path: string) {
  try {
    return statSync(path).isDirectory()
  } catch {
    return false
  }
}
export function stored(key: string) {
  try {
    return localStorage.getItem(key)
  } catch {
    return undefined
  }
}
export function warmUp(start: () => Promise<void>) {
  const job = start()
  job.catch(() => {})
  return { job }
}
export function noted() {
  try {
    JSON.parse('[')
  } catch {
    // malformed input is expected
  }
}
