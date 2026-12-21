export function streamReader(): (chunk: Uint8Array) => Uint8Array[] {
  const pieces: Uint8Array[] = []
  const take = (count: number): Uint8Array => {
    const out = new Uint8Array(count)
    let at = 0
    let whole = 0
    while (at < count) {
      const piece = pieces[whole]
      if (piece === undefined) break
      const part = piece.subarray(0, count - at)
      out.set(part, at)
      at += part.length
      if (part.length === piece.length) whole++
      else pieces[whole] = piece.subarray(part.length)
    }
    pieces.splice(0, whole)
    return out
  }
  return chunk => {
    pieces.push(chunk)
    return [take(1)]
  }
}
