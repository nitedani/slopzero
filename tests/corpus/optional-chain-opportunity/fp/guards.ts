declare function assertUsage(condition: unknown): void
export function check(input?: { value: string }) {
  assertUsage(input && input.value)
  if (!input || !input.value) return 'missing'
  return input.value
}
export const defined = (input?: { value: number }) => input !== undefined && input.value
