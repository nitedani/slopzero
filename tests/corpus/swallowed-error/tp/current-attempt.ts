export class Connection {
  private attempt = 0
  private lastError: unknown

  constructor(private readonly dial: () => Promise<void>) {}

  async connect() {
    const attempt = ++this.attempt
    try {
      await this.dial()
    } catch (error) {
      // ^ swallowed-error
      if (this.attempt === attempt) return
      this.lastError = error
    }
  }

  get failure() {
    return this.lastError
  }
}
