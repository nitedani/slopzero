import type { PageContextServer } from 'vike/types'

export function render(pageContext: PageContextServer): string {
  if (pageContext.errorWhileRendering && pageContext.is404) throw new Error('page failed twice')
  return pageContext.urlPathname
}
