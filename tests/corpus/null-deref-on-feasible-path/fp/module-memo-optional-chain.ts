interface Stamp {
  at: number
}

interface Found {
  st: Stamp
  name: string
}

export function reuse(st: Stamp, lastFound: Found | undefined): string {
  if (lastFound?.st === st) return lastFound.name
  return ''
}
