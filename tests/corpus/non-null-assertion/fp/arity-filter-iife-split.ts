declare function parseCommandArgs(args: string[], opts: Record<string, unknown>, min: number): { positionals: string[] }
declare function need(args: string[], min: number): void

export function cliAttach(args: string[]): [string, string] {
  const { positionals } = parseCommandArgs(args, {}, 2)
  return [positionals[0]!, positionals[1]!]
}

export function helperArity(args: string[]): string {
  need(args, 2)
  return args[0]! + args[1]!
}

export function headerBytes(bytes: Uint8Array): number {
  let at = 2
  while (at + 4 <= bytes.length) {
    if (bytes[at] === 0xff) {
      if (at + 9 > bytes.length) return 0
      return (bytes[at + 1]! << 8) | bytes[at + 8]!
    }
    at += 4
  }
  return 0
}

export function filteredItems(items: Array<{ done?: () => number }>): number[] {
  const asked = items.filter((item) => item.done)
  return asked.map((item) => item.done!())
}

export function filteredTruthies(items: Array<string | undefined>): number[] {
  return items.filter(Boolean).map((item) => item!.length)
}

export function guardedIife(res: { body?: { getReader(): unknown } }): void {
  if (!res.body) throw new Error('missing body')
  void (async () => {
    await Promise.resolve()
    return res.body!.getReader()
  })()
}

export function splitAndTail(text: string): string {
  const parts = text.split('\n')
  const tail = text.split('\n').slice(-1)[0]!
  return parts[0]! + tail
}
