import type { Writable } from 'node:stream'

export async function pump(source: AsyncIterable<Uint8Array>, out: Writable): Promise<void> {
  for await (const chunk of source) {
    out.write(chunk)
    // ^ stream-premature-write-before-drain
  }
  out.end()
}
