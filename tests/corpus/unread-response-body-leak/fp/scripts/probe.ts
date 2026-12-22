export async function probe(url: string): Promise<boolean> {
  const response = await fetch(url)
  return response.ok
}
