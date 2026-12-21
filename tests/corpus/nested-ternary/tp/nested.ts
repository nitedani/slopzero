export function pick(a: boolean, b: boolean) {
  return a ? (b ? 'both' : 'a') : 'none'
  // ^ nested-ternary
}
