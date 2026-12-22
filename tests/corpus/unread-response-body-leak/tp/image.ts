export async function download(url: string): Promise<ArrayBuffer | undefined> {
  // ^ unread-response-body-leak
  const response = await fetch(url)
  const type = response.headers.get('content-type') ?? ''
  if (!response.ok || !type.startsWith('image/')) return undefined
  return response.arrayBuffer()
}
