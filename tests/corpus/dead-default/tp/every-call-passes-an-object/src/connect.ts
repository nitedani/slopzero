export function connect(url: string, config: { retries?: number } = { retries: 3 }): string {
// ^ dead-default
  return `${url}?retries=${config.retries ?? 3}`
}
