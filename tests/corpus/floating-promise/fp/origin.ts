function watch(first: Promise<number>, second: Promise<number>) {
  void second.catch(console.log)
  return second
}
async function status(): Promise<number> {
  // ^ async-without-await
  return 200
}
export function run() {
  watch(Promise.resolve(1), Promise.reject(new Error('Delivery failed')))
  status()
}
