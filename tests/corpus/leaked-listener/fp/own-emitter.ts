import { EventEmitter } from 'node:events'

export class Doc extends EventEmitter {
  private size = 0

  constructor() {
    super()
    this.on('update', (change: string) => {
      this.size += change.length
    })
  }

  get length() {
    return this.size
  }
}

export class ServerDoc {
  private readonly doc = new Doc()
  private changes = 0

  constructor() {
    this.doc.on('update', () => {
      this.changes++
    })
  }

  get count() {
    return this.changes
  }
}

export class Board {
  private bytes = 0

  static open() {
    const doc = new Doc()
    return new Board(doc)
  }

  private constructor(readonly doc: Doc) {
    doc.on('update', (change: string) => {
      this.bytes += change.length
    })
  }

  get size() {
    return this.bytes
  }
}

export function capture(pool: EventEmitter, onEnd: (client: EventEmitter) => void) {
  const attach = (client: EventEmitter) => {
    client.on('end', () => onEnd(client))
  }
  pool.on('connect', attach)
}
