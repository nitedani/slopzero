const ALIASES = new Map<string, string>()
ALIASES.set('colour', 'color')
ALIASES.set('grey', 'gray')
const KNOWN: Record<string, boolean> = {}
KNOWN.color = true

export function normalize(name: string) {
  return ALIASES.get(name) ?? name
}
export function known(name: string) {
  return KNOWN[name] === true
}
