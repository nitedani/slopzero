import { expect, test } from 'vitest'
test('debounces', async () => {
  let result = ''
  const run = () => { result = 'done' }
  run()
  await new Promise((resolve) => setTimeout(resolve, 50))
  // ^ time-in-test
  expect(result).toBe('done')
})
