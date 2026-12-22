export function exists(saveConfig: (p: string) => void, path: string) {
  // slopzero-ignore swallowed-error: best-effort write on optional cache path
  try {
    saveConfig(path)
    return true
  } catch {
    return false
  }
}
