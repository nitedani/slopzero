class Run {
  constructor(readonly name: string) {}
  close() {}
}

export class Host {
  private run: Run | null = null

  async take(claim: (name: string) => Promise<void>) {
    const run = new Run('host')
    try {
      await claim(run.name)
      this.run = run
      await claim('done')
    } finally {
      if (this.run !== run) run.close()
    }
  }

  get current() {
    return this.run
  }
}
