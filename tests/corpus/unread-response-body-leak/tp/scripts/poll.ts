export async function poll(url: string): Promise<void> {
  // ^ unread-response-body-leak
  for (;;) {
    const response = await fetch(url)
    if (response.ok) return
  }
}
