import { readFile } from 'node:fs/promises'
import { join, normalize, sep } from 'node:path'

function fileIn(dir: string, path: string): string | undefined {
  const root = normalize(dir)
  const candidate = normalize(join(root, path))
  if (candidate !== root && !candidate.startsWith(root + sep)) return undefined
  return join(candidate, 'index.html')
}

export function GET(req: Request): Promise<string> {
  const path = fileIn('/srv', new URL(req.url).pathname) ?? '/srv/index.html'
  return readFile(path, 'utf8')
}
