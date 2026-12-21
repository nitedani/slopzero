export function Clock() {
  const stamp = Date.now()
  // ^ ssr-nondeterministic-render
  return <time data-ts={stamp} />
}
