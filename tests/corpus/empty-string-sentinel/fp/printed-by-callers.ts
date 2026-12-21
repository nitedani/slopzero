function tagSection(name: string | undefined) {
  if (!name) return ''
  return name.trim() + ' '
}
function inBundle(path: string | undefined) {
  if (path === undefined) return ''
  return path.slice(1)
}
export function heading(name: string | undefined, path: string | undefined) {
  return `${tagSection(name)}${inBundle(path)}`
}
