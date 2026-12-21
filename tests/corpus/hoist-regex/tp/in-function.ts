export function words(title: string) {
  return title.split(new RegExp('\\s+'))
  // ^ hoist-regex
}
export function emails(lines: string[]) {
  const found: string[] = []
  for (const line of lines) {
    if (/^(?:[a-z0-9._-]+)@(?:[a-z0-9-]+\.)+[a-z]{2,}$/i.test(line)) found.push(line)
    // ^ hoist-regex
  }
  return found
}
