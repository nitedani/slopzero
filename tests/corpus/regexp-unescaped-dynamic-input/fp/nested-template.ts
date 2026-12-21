function escapeRegExp(text: string): string {
  return text.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')
}

export function underDirectory(dir: string, nested: boolean): RegExp {
  return new RegExp(`^${nested ? `${escapeRegExp(dir)}/` : escapeRegExp(dir)}`)
}
