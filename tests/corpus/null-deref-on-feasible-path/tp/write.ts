async function locked(task: () => Promise<void>) {
  try {
    await Promise.resolve().then(task)
    return { ok: true }
  } catch {
    return { ok: false }
  }
}

async function write<T>(op: () => Promise<T>): Promise<T> {
  let found: T | undefined
  const result = await locked(async () => {
    found = await op()
  })
  if (!result.ok) throw new Error('the project write did not complete')
  return found as T
  // ^ unsafe-type-assertion
}

export async function run() {
  const result = await write(async () => undefined)
  return result.ok
  // ^ null-deref-on-feasible-path
}
