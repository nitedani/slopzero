export async function probe(url: string): Promise<boolean> {
  // ^ unread-response-body-leak
  const response = await fetch(url)
  return response.ok
}
