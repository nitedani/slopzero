import type { Readable } from 'node:stream'

export function watch(stream: Readable, done: () => void): void {
  let text = ''
  stream.on('data', (chunk: Buffer) => {
    text = (text + String(chunk)).slice(-200)
    if (text.includes('written to file')) done()
  })
}
