import type { Readable } from 'node:stream'

export function watch(stream: Readable, done: (value: number) => void): void {
  let text = ''
  stream.on('data', (chunk: Buffer) => {
    text += String(chunk)
    // ^ utf8-chunk-boundary-corruption
    done(text.indexOf('OK'))
  })
}
