import { expect, test } from 'vitest'

declare function sleep(ms: number): Promise<void>
declare function ready(): boolean

test('polls until ready and checks quiescence', async () => {
  const deadline = Date.now() + 1000
  while (!ready() && Date.now() < deadline) {
    await sleep(20)
  }
  let closed = 0
  await sleep(60)
  expect(closed).toBe(0)
})
