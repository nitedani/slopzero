type Settings = { theme: string }

declare function isSettings(value: unknown): value is Settings

export function load(text: string): Settings {
  const settings = JSON.parse(text) as Settings
  // ^ unsafe-type-assertion
  if (!isSettings(settings)) throw new Error(`settings must have a theme: ${text}`)
  return settings
}
export function unquote(line: string) {
  const match = /^name = (".*")$/.exec(line)
  if (!match) return undefined
  return JSON.parse(match[1]!) as string
  // ^ unsafe-type-assertion
}
