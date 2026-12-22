import type { Readable } from 'node:stream'

export function watch(stream: Readable, done: (value: string) => void): void {
  let text = ''
  stream.on('data', (chunk: Buffer) => {
    text += String(chunk)
    // ^ utf8-chunk-boundary-corruption
    if (text.includes('written to file')) done(text)
  })
}
