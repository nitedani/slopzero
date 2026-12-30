type Waiting = { resolve(): void; reject(error: unknown): void }

export async function send(run: () => Promise<void>, waiting: Waiting[]) {
  try {
    await run()
    for (const { resolve } of waiting) resolve()
  } catch (error) {
    for (const { reject } of waiting) reject(error)
  }
}

export async function runAll(tasks: (() => Promise<void>)[]) {
  const failed: unknown[] = []
  let reason: unknown
  for (const task of tasks) {
    try {
      await task()
    } catch (error) {
      if (failed.length === 0) failed.push(error)
    }
    try {
      await task()
    } catch (error) {
      reason ??= error
    }
  }
  return { failed, reason }
}

export class Lane {
  private attempt: Promise<void> | null = null
  private closed = false

  async follow(attempt: Promise<void>, onLost: (error: unknown) => void) {
    this.attempt = attempt
    try {
      await attempt
    } catch (error) {
      if (this.attempt !== attempt) return
      onLost(error)
    }
  }

  async run(work: () => Promise<void>, onLost: (error: unknown) => void) {
    try {
      await work()
    } catch (error) {
      if (this.closed) return
      onLost(error)
    }
  }

  close() {
    this.closed = true
  }
}

export async function copy(text: string): Promise<boolean> {
  try {
    await navigator.clipboard.writeText(text)
    return true
  } catch {
    return false
  }
}
