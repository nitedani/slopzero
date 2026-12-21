const JSON_TYPE = 'content-type'

export function headers(json: boolean): Record<string, string> {
  return { accept: 'text/plain', ...(json && { [JSON_TYPE]: 'application/json' }) }
}
