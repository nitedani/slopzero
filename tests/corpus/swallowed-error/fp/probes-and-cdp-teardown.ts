declare function readFile(path: string, enc: string): Promise<string>
declare const cdp: { send(method: string): Promise<void> }

export async function readOptional(path: string): Promise<string | undefined> {
  try {
    return await readFile(path, 'utf8')
  } catch {
    return undefined
  }
}

export function track(job: Promise<string>, onDone: () => void): Promise<string> {
  void job.finally(onDone).catch(() => {})
  return job
}

export function cleanupCdp(): void {
  void cdp.send('Runtime.disable').catch(() => {})
  void cdp.send('Page.screencastFrameAck').catch(() => {})
}
