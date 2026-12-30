const CODES: Readonly<Record<string, string>> = { BUSY: 'unavailable', NOAUTH: 'denied' }
const HEX: string[] = []
for (let byte = 0; byte < 256; byte++) HEX.push(byte.toString(16).padStart(2, '0'))

export function codeOf(reply: string): string {
  let code = 'failed'
  const [word] = reply.split(' ')
  if (word !== undefined && word in CODES) code = CODES[word]
  return code
}
export function toHex(bytes: Uint8Array): string {
  let text = ''
  for (const byte of bytes) text += HEX[byte]
  return text
}
