const sections = ['logs', 'metrics']

export function openAll(origin: string): URL[] {
  return sections.map((name) => new URL(`/pages/${name}`, origin))
}

export function openInline(origin: string): URL[] {
  return ['a', 'b'].map((name) => new URL(`/pages/${name}`, origin))
}
