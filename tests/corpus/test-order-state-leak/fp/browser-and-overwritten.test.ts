declare function describe(name: string, fn: () => void): void
declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }
declare function render(n: number): number
declare const page: { evaluate(fn: () => void): Promise<void> }

describe('overwritten', () => {
  let width = 0
  let seen = 0

  it('sets the width first', async () => {
    width = 10
    seen = render(width)
    expect(seen).toBe(10)
    await page.evaluate(() => {
      document.title = 'one'
    })
  })

  it('sets the width again', () => {
    width = 20
    seen = render(width)
    expect(seen).toBe(20)
  })
})
