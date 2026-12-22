export function filterRegularFile(stat: { isFile(): boolean } | null): boolean {
  // Defensive `isFile`: glob can match dangling symlinks or directories whose
  // names happen to end in `.node`.
  if (!stat?.isFile()) return false
  return true
}
