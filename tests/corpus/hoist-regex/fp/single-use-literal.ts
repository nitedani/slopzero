export function trimZero(n: number) {
  return (n / 1e6).toFixed(1).replace(/\.0$/, '')
}
export function allDigits(keys: string[]) {
  return keys.every(k => /^\d+$/.test(k))
}
export function isScript(id: string) {
  return /\.(js|mjs|cjs|ts|tsx|jsx)$/.test(id)
}
