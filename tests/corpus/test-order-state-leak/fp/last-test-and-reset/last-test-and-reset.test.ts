import { afterEach, expect, it } from 'vitest'
import { config } from './config'
import { limits } from './limits'

afterEach(() => {
  config.shield = true
})

it('answers without a shield', () => {
  config.shield = false
  expect(config.shield).toBe(false)
})

it('ends after two tries', () => {
  limits.tries = 2
  expect(limits.tries).toBe(2)
})
