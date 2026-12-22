import { stat } from 'node:fs/promises'

function makeReader(path: string) {
  let cached: { stamp: number; text: string } | undefined
  return async () => {
    const stamp = await stat(path).then(s => s.mtimeMs, () => -1)
    if (cached?.stamp === stamp) return cached.text
    cached = { stamp, text: path }
    return path
  }
}

export const read = makeReader('data')
export const first = read()
