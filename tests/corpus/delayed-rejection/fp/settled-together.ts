declare function send(message: string): Promise<string>

export class Queue {
  private last: Promise<unknown> = Promise.resolve()

  async add(message: string) {
    const before = this.last
    const sent = this.sendAfter(before, message)
    const started = Promise.allSettled([before, sent])
    this.last = started
    await started
    return await sent
  }

  private async sendAfter(before: Promise<unknown>, message: string) {
    await before
    return await send(message)
  }
}
