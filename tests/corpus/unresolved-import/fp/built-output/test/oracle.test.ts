import { parse } from '../packages/lib/dist/parser.js'
import { expect, it } from 'vitest'

it('parses', () => {
  expect(parse('a')).toEqual(['a'])
})
