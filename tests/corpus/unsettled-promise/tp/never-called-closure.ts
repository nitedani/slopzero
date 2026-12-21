export function neverCalled(): Promise<number> {
  return new Promise<number>(resolve => {
    // ^ unsettled-promise
    const later = () => resolve(1)
    // ^ unused-binding
  })
}
