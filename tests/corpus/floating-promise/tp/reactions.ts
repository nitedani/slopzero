declare function load(): Promise<string>
export function refresh() {
  Promise.resolve().then(() => load())
  // ^ floating-promise
  Promise.resolve().then(() => { throw new Error('Delivery failed') })
  // ^ floating-promise
}
async function retry() {
  try {
    return await load()
  } catch (error) {
    console.error(error)
    return load()
  }
}
export function schedule() {
  retry()
  // ^ floating-promise
}
