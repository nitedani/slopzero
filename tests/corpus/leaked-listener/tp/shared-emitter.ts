import type { EventEmitter } from 'node:events'

export class Counter {
  private count = 0
  private readonly bus: EventEmitter

  constructor(bus: EventEmitter) {
    this.bus = bus
    this.bus.on('update', () => {
      // ^ leaked-listener
      this.count++
    })
  }

  get total() {
    return this.count
  }
}
