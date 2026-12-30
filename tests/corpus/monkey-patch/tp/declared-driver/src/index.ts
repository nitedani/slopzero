import type { Client } from './driver.js'

export function capture(client: Client, onQuery: (text: string) => void) {
  const query = client.query.bind(client)
  client.query = (text) => {
    // ^ monkey-patch
    onQuery(text)
    return query(text)
  }
}
