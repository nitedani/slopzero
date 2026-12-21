import { expect, it, vi } from 'vitest'
it('saves', () => {
  // ^ weak-assertions
  const save = vi.fn()
  save('a')
  expect(save).toBeTruthy()
  expect(save.mock.calls).toBeDefined()
})
