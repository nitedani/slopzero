export function guard(isDirty: () => boolean) {
  globalThis.addEventListener('beforeunload', (event) => {
  // ^ leaked-listener
    if (isDirty()) event.preventDefault()
  })
}
