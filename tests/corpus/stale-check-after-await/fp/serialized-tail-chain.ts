export class SerializedLog {
  private tail: Promise<unknown> = Promise.resolve()
  private loaded: string | undefined

  enqueue<T>(fn: () => Promise<T>): Promise<T> {
    const next = this.tail.then(fn, fn)
    this.tail = next.catch(() => {})
    return next
  }

  append(line: string): Promise<void> {
    return this.enqueue(() => this.writeLoaded(line))
  }

  private async writeLoaded(line: string): Promise<void> {
    if (this.loaded === undefined) {
      const initial = await Promise.resolve('')
      this.loaded = initial.trim()
    }
    this.loaded += line
  }
}
