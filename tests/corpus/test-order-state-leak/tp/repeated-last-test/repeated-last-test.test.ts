import { expect, it } from 'vitest'
import { limits } from './limits'

it.each([1, 2])('ends after %i tries', (tries) => {
  expect(limits.tries).toBe(5)
  limits.tries = tries
  // ^ test-order-state-leak
})
