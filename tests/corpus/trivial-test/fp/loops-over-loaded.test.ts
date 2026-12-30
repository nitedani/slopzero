import { readFileSync } from 'node:fs'
import { expect, it } from 'vitest'

const { exports } = JSON.parse(readFileSync('package.json', 'utf8')) as { exports: Record<string, { default: string; worker: string }> }

for (const [path, entry] of Object.entries(exports)) {
  it(`serves ${path} to workers`, () => {
    expect(entry.worker).toBe(entry.default)
  })
}
