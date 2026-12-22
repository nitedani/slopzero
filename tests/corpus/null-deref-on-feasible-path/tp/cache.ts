import { stat } from 'node:fs/promises'

function makeReader(path: string) {
  let cached: { stamp: number; text: string } | undefined
  return async () => {
    const stamp = await stat(path).then(s => s.mtimeMs, () => undefined)
    if (cached?.stamp === stamp) return cached.text
    // ^ null-deref-on-feasible-path
    cached = { stamp, text: path }
    return path
  }
}

export const read = makeReader('data')
export const first = read()
