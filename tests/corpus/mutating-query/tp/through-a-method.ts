export class Counter {
  private readonly known = new Map<string, number>()
  private reads = 0

  private count(key: string): number {
    this.reads++
    return this.known.get(key) ?? 0
  }

  getCount(key: string): number {
    // ^ mutating-query
    return this.count(key)
  }

  get total() {
    return this.reads
  }
}
