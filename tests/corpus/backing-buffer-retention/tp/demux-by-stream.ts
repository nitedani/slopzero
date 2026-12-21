export function onFrame(queues: Map<number, Uint8Array[]>, chunk: Uint8Array, id: number): void {
  const header = chunk[0] ?? 0
  const payload = chunk.subarray(5, 5 + header)
  const queue = queues.get(id) ?? []
  queue.push(payload)
  // ^ backing-buffer-retention
  queues.set(id, queue)
}
