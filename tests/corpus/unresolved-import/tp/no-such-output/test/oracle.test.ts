import { parse } from '../packages/lib/dist/parser.js'
// ^ unresolved-import
import { expect, it } from 'vitest'

it('parses', () => {
  expect(parse('a')).toEqual(['a'])
})
