export async function failed(urls: string[]): Promise<string[]> {
  const failures: string[] = []
  for (const url of urls) {
    const response = await fetch(url)
    // ^ await-in-loop
    if (!response.ok) failures.push(url)
  }
  return failures
}
