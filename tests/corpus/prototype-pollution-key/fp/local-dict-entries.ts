export function filterStaticRedirects(redirects: Record<string, string>): Record<string, string> {
  const out: Record<string, string> = {}
  for (const [source, target] of Object.entries(redirects)) {
    if (source.startsWith('/')) {
      out[source] = target
    }
  }
  return out
}
