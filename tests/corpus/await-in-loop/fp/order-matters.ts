declare function stopOne(name: string): Promise<void>
declare function fail(message: string): never
declare const lifecycle: { projectAdded(name: string): Promise<void> }

export async function stopAll(live: Map<string, number>) {
  for (const name of [...live.keys()].reverse()) await stopOne(name)
}
export async function addAll(names: string[]) {
  for (const name of names) {
    await lifecycle.projectAdded(name)
  }
}
export async function check(urls: string[], get: (url: string) => Promise<number>) {
  for (const url of urls) {
    const status = await get(url)
    if (status !== 200) fail(url)
  }
}
export async function exitOnFailure(urls: string[], get: (url: string) => Promise<number>) {
  for (const url of urls) {
    if ((await get(url)) !== 200) process.exit(1)
  }
}
