export class Counter {
  private count = 0
  increment() {
    this.count += 1
  }
  get value() {
    return this.count
  }
}
export class Timer {
  private reset = () => Date.now()
  start() { return this.reset() }
}
