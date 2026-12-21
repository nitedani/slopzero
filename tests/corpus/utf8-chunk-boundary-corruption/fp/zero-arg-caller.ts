import { StringDecoder } from 'node:string_decoder'
import { open } from 'node:fs/promises'

class Tailer {
  private offset = 0
  private partial = ''
  private readonly decoder = new StringDecoder('utf8')

  async pull(path: string): Promise<string[]> {
    const handle = await open(path)
    const buf = Buffer.alloc(4096)
    const { bytesRead } = await handle.read(buf, 0, buf.length, this.offset)
    this.offset += bytesRead
    this.partial += this.decoder.write(buf.subarray(0, bytesRead))
    const lines = this.partial.split('\n')
    this.partial = lines.pop() ?? ''
    return lines
  }
}

export const tailer = new Tailer()

export function follow(path: string): void {
  void tailer.pull(path).then(() => undefined)
}
