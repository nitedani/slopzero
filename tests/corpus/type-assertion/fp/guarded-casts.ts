export function fields(value: unknown) {
  if (typeof value !== 'object' || value === null) return {}
  return value as Record<string, unknown>
}
export function entries(value: unknown) {
  return value && typeof value === 'object' ? (value as Record<string, unknown>) : {}
}
