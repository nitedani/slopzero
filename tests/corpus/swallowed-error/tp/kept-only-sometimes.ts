export async function runAll(tasks: (() => Promise<void>)[]) {
  const failed: unknown[] = []
  for (const [i, task] of tasks.entries()) {
    try {
      await task()
      // ^ await-in-loop
    } catch (error) {
      // ^ swallowed-error
      if (i === 0) failed.push(error)
    }
  }
  return failed
}
