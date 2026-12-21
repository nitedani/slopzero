declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }
declare function readMode(): string

it('puts the mode back from the saved value', () => {
  const original = process.env.APP_MODE
  try {
    process.env.APP_MODE = 'test-custom'
    expect(readMode()).toBe('test-custom')
  } finally {
    process.env.APP_MODE = original
  }
})
