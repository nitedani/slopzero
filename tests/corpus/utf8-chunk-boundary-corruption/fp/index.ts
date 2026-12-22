import type { Readable } from 'node:stream'

export function watch(stream: Readable, done: () => void): void {
  let text = ''
  stream.on('data', (chunk: Buffer) => {
    text = text + String(chunk)
    if (text.indexOf('OK') >= 0) done()
    // ^ index-membership
  })
}
