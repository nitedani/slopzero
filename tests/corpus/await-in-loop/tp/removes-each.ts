type Remove = (path: string) => Promise<void>

export async function uninstall(dir: string, folders: string[], rm: Remove) {
  await rm(dir)
  for (const folder of folders) await rm(folder)
  // ^ await-in-loop
}
