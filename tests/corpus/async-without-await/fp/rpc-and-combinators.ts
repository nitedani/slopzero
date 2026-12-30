declare class DurableObject {}

type Named = {
  readonly label: string
}

export class Directory extends DurableObject implements Named {
  readonly label = 'directory'
  private readonly rooms = new Map<string, number>()

  async size(id: string): Promise<number> {
    return this.rooms.get(id) ?? 0
  }
}

export async function takeAll(frames: string[], receive: (frame: string) => number) {
  return await Promise.allSettled(frames.map(async (frame) => receive(frame)))
}

export async function* pages(keys: string[]): AsyncGenerator<string[]> {
  for (let at = 0; at < keys.length; at += 100) yield keys.slice(at, at + 100)
}
