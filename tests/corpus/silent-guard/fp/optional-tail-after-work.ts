export function sendFrame(writeHead: (n: number) => void, writeBody: (b: string) => void, body?: string) {
  writeHead(body ? body.length : 0)
  if (!body) return
  writeBody(body)
}
