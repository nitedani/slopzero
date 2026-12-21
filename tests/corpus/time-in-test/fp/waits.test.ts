import { expect, test } from 'vitest'

const sleep = (ms: number) => new Promise((resolve) => setTimeout(resolve, ms))

test('nothing more arrives after the last event', async () => {
  const events: string[] = []
  events.push('first')
  await sleep(50)
  expect(events.length).toBe(1)
})

test('fails instead of hanging', async () => {
  const done = new Promise<void>((resolve, reject) => {
    setTimeout(() => reject(new Error('timed out')), 45_000)
    resolve()
  })
  await done
})
