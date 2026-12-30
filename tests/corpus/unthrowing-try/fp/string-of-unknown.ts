export function describe(error: unknown): string {
  try {
    return String(error)
  } catch {
    // ^ swallowed-error
    return Object.prototype.toString.call(error)
  }
}
