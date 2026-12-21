export function size(path: string, stat: (path: string) => { size: number } | undefined) {
  /* v8 ignore next -- defensive */
  return stat(path)?.size ?? 0
}
export function digits(text: string) {
  // defensive: parseInt on a digit string cannot produce NaN, but the type allows it
  return Number.parseInt(text, 10) || 0
}
export function load(read: () => number) {
  try {
    return read()
  } catch {
    // defensive, a dangling symlink makes the read fail even though the glob matched it
    return -1
  }
}
