declare function report(error: unknown): never

export function load(url: string) {
  return fetch(url).then((response) => response.json()).then((data) => String(data)).catch(report)
  // ^ then-chain
}
export async function ping(url: string) {
  const response = await fetch(url)
  return response.text().then((text) => {
  // ^ then-chain
    const trimmed = text.trim()
    return trimmed.length
  })
}
