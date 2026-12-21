// Workaround for https://github.com/shikijs/shiki/issues/1234: the highlighter
// keeps the grammar loaded after dispose, so the first call creates it.
export const first = true
export function render(code: string) {
  // Workaround, see above
  return code.trim()
}
export function other(code: string) {
  // Same hack, see highlight/getHighlighter.ts
  return code.toUpperCase()
}
