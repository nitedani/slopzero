export const port = (raw?: string) => raw || '80'
export const limit = (raw?: number) => raw || 10
export const enabled = (raw: boolean | undefined, fallback: boolean) => raw || fallback
export const size = (raw?: bigint) => raw || 1n
declare function assert(condition: unknown): void
export function check(a?: object, b?: object) {
  assert(a || b)
  if (a || b) return 'set'
  return 'empty'
}
