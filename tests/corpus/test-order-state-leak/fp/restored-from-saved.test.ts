declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }
declare function readMode(): string
declare function useMode(mode: string): void

it('puts the mode back from the saved value', () => {
  const current = process.env.APP_MODE
  useMode('test-custom')
  try {
    expect(readMode()).toBe('test-custom')
  } finally {
    process.env.APP_MODE = current
  }
})
