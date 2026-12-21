export function pingAll(urls: string[], report: (error: unknown) => void) {
  urls.forEach(async (url) => {
  // ^ unread-response-body-leak
    try {
      await fetch(url)
    } catch (error) {
      report(error)
    }
  })
}
