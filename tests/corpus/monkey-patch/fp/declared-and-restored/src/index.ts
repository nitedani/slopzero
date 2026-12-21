declare global {
  interface Window {
    track: (event: string) => void
  }
}
declare module 'store' {
  interface Api {
    reset: () => void
  }
}
export function install(win: Window, api: { reset: () => void }) {
  win.track = () => {}
  api.reset = () => {}
}
export function bridge(g: { chrome?: object }) {
  if (typeof chrome === 'undefined') {
    g.chrome = {}
    // ^ param-mutation
  }
}
declare const chrome: object | undefined
export function swap(target: { close: () => void }) {
  const original = target.close
  target.close = original
}
