class Sequence {
  private readonly marks = new Map<string, number>()
  next(key: string): number {
    this.marks.set(key, 1)
    return this.marks.size
  }
}
type Transaction = { sequence: Sequence; undo: string[] }
export function storeHead(tx: Transaction, key: string): number {
  const mark = tx.sequence.next(key)
  tx.undo.push(key)
  // ^ param-mutation
  return mark
}
export function storeOne({ sequence, undo }: Transaction, key: string): number {
  undo.push(key)
  // ^ param-mutation
  return sequence.next(key)
}
export function createSequence(): Sequence {
  return new Sequence()
}
