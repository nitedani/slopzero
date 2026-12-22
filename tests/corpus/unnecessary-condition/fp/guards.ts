export function poll(register: (stop: () => void) => void) {
  let stopped = false
  register(stop)
  if (stopped) return 'done'
  return 'running'
  function stop() { stopped = true }
}
export function present(x: string | { value: string }) {
  return typeof x === 'object' && x !== null
}
export function side(value: 'left' | 'right') {
  if (value === 'left') return 0
  if (value === 'right') return 1
  throw new Error('unknown side')
}
