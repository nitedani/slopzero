export function Clock() {
  const stamp = Date.now()
  return <time data-ts={stamp} />
}
