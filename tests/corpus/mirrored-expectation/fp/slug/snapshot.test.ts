import { expect, test } from 'vitest'
import { slug } from './slug'

test('keeps the slug when the title is read back', () => {
  const before = slug('Hello World')
  slug('Another Title')
  expect(slug('Hello World')).toEqual(before)
})
