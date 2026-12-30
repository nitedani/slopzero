export class Retry {
  private lastError: unknown

  async attempt<T>(call: () => Promise<T>): Promise<T | undefined> {
    try {
      return await call()
    } catch (error) {
      this.lastError = error
      return undefined
    }
  }

  end(): Promise<never> {
    return Promise.reject(this.lastError)
  }
}
