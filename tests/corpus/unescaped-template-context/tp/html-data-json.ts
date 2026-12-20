export function errorPage(urlOriginal: string): string {
  return `<p>Invalid URL: <code>${JSON.stringify(urlOriginal)}</code></p>`
  // ^ unescaped-template-context
}
