declare function readRemoteAccount(root: string): Promise<string>
declare function writeRemoteAccount(root: string, content: string): Promise<void>
declare function sendRemote(next: string): Promise<{ ok: boolean }>

export async function update(root: string, next: string) {
  const before = await readRemoteAccount(root)
  await writeRemoteAccount(root, next)
  const sent = await sendRemote(next)
  if (!sent.ok) {
    await writeRemoteAccount(root, before)
  }
}
