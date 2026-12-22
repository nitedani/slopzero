export async function check(url: string): Promise<boolean> {
  // ^ unread-response-body-leak
  const response = await fetch(url)
  return response.ok
}

export async function untilReady(run: () => Promise<boolean>): Promise<void> {
  while (!(await run())) {
    await new Promise(resolve => setTimeout(resolve, 1000))
  }
}

export function start(url: string): Promise<void> {
  return untilReady(() => check(url))
}
