export type Observer = { done: Promise<void>; failed?: (error: Error) => void }

export class Live {
  notifyClient = () => {}

  wentStale() {
    this.notifyClient()
  }
}
