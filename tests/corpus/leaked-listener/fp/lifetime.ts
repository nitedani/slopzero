import { request } from 'node:http'

export function fetchText(url: string) {
  return new Promise<string>((resolve, reject) => {
    const req = request(url, (res) => {
      res.on('data', (chunk: string) => resolve(chunk))
    })
    req.on('error', (error) => reject(error))
    req.end()
  })
}
export function route(req: { on(event: string, handler: (data: string) => void): void }) {
  return new Promise<string>((resolve) => {
    req.on('data', (data) => resolve(data))
  })
}
let registered = false
// ^ module-state
export function onExit(cleanup: () => void) {
  if (registered) return
  registered = true
  process.on('exit', () => cleanup())
}
function init(log: (type: string) => void) {
  window.addEventListener('resize', () => log('resize'))
}
init(console.warn)
