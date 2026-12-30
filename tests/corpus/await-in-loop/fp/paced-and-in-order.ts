type Send = (text: string) => Promise<unknown>

const wait = (ms: number) => new Promise((resolve) => setTimeout(resolve, ms))

export async function type(words: string[], show: (word: string) => void) {
  for (const word of words) {
    await wait(140)
    show(word)
  }
}

export async function transact(send: Send, steps: string[]) {
  const results: unknown[] = []
  await send('BEGIN')
  for (const step of steps) results.push(await send(step))
  await send('COMMIT')
  return results
}

export async function settle(tasks: { run: () => Promise<number>; done: (n: number) => void }[]) {
  const answers = tasks.map(({ run }) => run())
  for (const [i, { done }] of tasks.entries()) done(await answers[i])
}

export async function followUp(send: Send, queries: string[], done: (row: unknown) => void) {
  // One at a time: the driver takes no query while two are waiting.
  for (const query of queries) done(await send(query))
}
