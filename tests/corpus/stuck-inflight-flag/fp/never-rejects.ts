async function pull(fetchRows: () => Promise<number[]>): Promise<number[]> {
  try {
    return await fetchRows()
  } catch (error) {
    process.exitCode = error instanceof Error ? 1 : 2
    return []
  }
}

export class Sync {
  private syncing = false
  readonly rows: number[] = []

  async run(fetchRows: () => Promise<number[]>) {
    if (this.syncing) return
    this.syncing = true
    this.rows.splice(0, this.rows.length, ...(await pull(fetchRows)))
    this.syncing = false
  }
}
