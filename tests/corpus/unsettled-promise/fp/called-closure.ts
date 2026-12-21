export function calledLater(): Promise<number> {
  return new Promise<number>(resolve => {
    const later = () => resolve(1)
    setTimeout(later, 5)
  })
}
