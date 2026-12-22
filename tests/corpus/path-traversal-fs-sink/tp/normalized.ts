import { readFile } from 'node:fs/promises'
import { join, normalize } from 'node:path'

function fileIn(dir: string, path: string): string | undefined {
  const root = normalize(dir)
  const candidate = normalize(join(root, path))
  return join(candidate, 'index.html')
}

export function GET(req: Request): Promise<string> {
  const path = fileIn('/srv', new URL(req.url).pathname) ?? '/srv/index.html'
  return readFile(path, 'utf8')
  // ^ path-traversal-fs-sink
}
