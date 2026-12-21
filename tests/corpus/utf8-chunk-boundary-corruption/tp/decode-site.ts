import { open } from 'node:fs/promises'

export class Tailer {
  private offset = 0
  private partial = ''

  async pull(path: string): Promise<string[]> {
    const handle = await open(path)
    const buf = Buffer.alloc(4096)
    const { bytesRead } = await handle.read(buf, 0, buf.length, this.offset)
    this.offset += bytesRead
    this.partial += buf.subarray(0, bytesRead).toString('utf8')
    // ^ utf8-chunk-boundary-corruption
    const lines = this.partial.split('\n')
    this.partial = lines.pop() ?? ''
    return lines
  }
}
