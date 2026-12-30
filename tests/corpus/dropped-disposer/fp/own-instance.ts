export class Attempt {
  private readonly listeners = new Set<() => void>()

  constructor() {
    this.onChange(() => this.count())
  }

  onChange(listener: () => void) {
    this.listeners.add(listener)
    return () => {
      this.listeners.delete(listener)
    }
  }

  private count() {
    return this.listeners.size
  }
}
