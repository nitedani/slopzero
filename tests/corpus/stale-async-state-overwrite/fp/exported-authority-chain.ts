export class AuthorityStore {
  private chain: Promise<void> = Promise.resolve()
  private seq = 0

  async runInAuthorityChain<T>(fn: () => Promise<T>): Promise<T> {
    const prev = this.chain
    let release!: () => void
    this.chain = new Promise<void>((r) => {
      release = r
    })
    await prev
    try {
      return await fn()
    } finally {
      release()
    }
  }

  private async nextKeySeq(): Promise<number> {
    const cur = this.seq
    await Promise.resolve()
    this.seq = cur + 1
    return this.seq
  }

  allocate(): Promise<number> {
    return this.runInAuthorityChain(() => this.nextKeySeq())
  }
}
