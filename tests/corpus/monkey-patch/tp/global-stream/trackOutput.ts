export function trackOutput(seen: (text: string) => void) {
  const streams = ['stdout', 'stderr'] as const
  for (const name of streams) {
    const write = process[name].write
    process[name].write = function (...args: unknown[]) {
      // ^ monkey-patch
      seen(String(args[0]))
      return write.apply(process[name], args as never)
    }
  }
}
