export async function retry(url: string): Promise<ArrayBuffer> {
  for (let attempt = 1; ; attempt++) {
    const response = await fetch(url)
    if (response.ok) return response.arrayBuffer()
    if (attempt === 4) throw new Error(response.status === 404 ? 'Missing asset' : 'Download failed')
  }
}
