declare function load(): Promise<string>
interface Poll { reload(): Promise<string> }
function usePoll(fallback: string): Poll {
  async function reload() {
    try {
      return await load()
    } catch (error) {
      console.error(error)
      return fallback
    }
  }
  return { reload }
}
export function refresh() {
  const poll = usePoll('missing')
  poll.reload()
  let ready = false
  Promise.resolve().then(() => { ready = true })
  return () => ready
}
export function wait() {
  return new Promise<void>(resolve => { resolve() })
}
export function start() {
  wait()
}
export function schedule() {
  let ready = false
  function markReady() { ready = true }
  Promise.resolve().then(markReady)
  return () => ready
}
