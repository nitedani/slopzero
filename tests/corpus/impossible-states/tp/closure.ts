export function createLoader() {
  // ^ impossible-states
  let loading = false
  let error: string | null = null
  let data: string | null = null

  function start() {
    loading = true
    error = null
    data = null
  }

  function fail(reason: string) {
    loading = false
    error = reason
    data = null
  }

  function finish(value: string) {
    loading = false
    error = null
    data = value
  }

  return { start, fail, finish, status: () => (loading ? 'loading' : (error ?? data ?? 'idle')) }
}
