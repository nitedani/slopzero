import { expect, test } from 'vitest'
import { colors } from './colors.js'

test('keeps the hole', () => {
  expect(colors(1)).toStrictEqual([, 'red'])
})
