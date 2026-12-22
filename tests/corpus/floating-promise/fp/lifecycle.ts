class ChannelLifecycle {
  private wake?: () => void
  private pending?: Promise<number>
  private async run() {
    await new Promise<void>(resolve => { this.wake = resolve })
    return 1
  }
  close() {
    if (this.pending) return this.pending
    this.pending = this.run()
    return this.pending
  }
}
export function close(channel: ChannelLifecycle) {
  channel.close()
}
