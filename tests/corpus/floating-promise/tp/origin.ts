function watch(first: Promise<number>, second: Promise<number>) {
  void first.catch(console.log)
  return second
}
export function run() {
  watch(Promise.resolve(1), Promise.reject(new Error('Delivery failed')))
  // ^ floating-promise
  Object.assign(Promise.reject(new Error('Delivery failed')), { status: 1 })
  // ^ floating-promise
}
export function insert(queue: { splice(index: number, count: number): Promise<number> }) {
  queue.splice(0, 0)
  // ^ floating-promise
}
