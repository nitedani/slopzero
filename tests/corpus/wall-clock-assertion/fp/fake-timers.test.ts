declare const vi: {
  useFakeTimers(): void
  advanceTimersByTime(ms: number): void
}
declare function expect(v: unknown): { toBe(expected: unknown): void }

export function runFakeTimerCheck(path: { takesLossy(bytes: number, now: number): boolean }) {
  vi.useFakeTimers()
  vi.advanceTimersByTime(2000)
  const now = performance.now()
  expect(path.takesLossy(1000, performance.now())).toBe(false)
  expect(path.takesLossy(1000, now - 10)).toBe(true)
}
