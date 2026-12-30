class Sequence {
  private readonly marks = new Map<string, number>()
  next(key: string): number {
    this.remember(key)
    return this.marks.size
  }
  private remember(key: string): void {
    this.marks.set(key, 1)
  }
}
type Transaction = { sequence: Sequence; undo: string[] }
function storeCells({ sequence }: Transaction, keys: string[]): number {
  let version: number | undefined
  const write = (key: string) => {
    version ??= sequence.next(key)
  }
  for (const key of keys) write(key)
  return version ?? 0
}
export function storeHead(tx: Transaction, key: string): number {
  return tx.sequence.next(key) + storeCells(tx, [key])
}
export function storeOne({ sequence }: Transaction, key: string): number {
  return sequence.next(key)
}
export function createSequence(): Sequence {
  return new Sequence()
}
