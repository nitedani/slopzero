import type { Live, Observer } from './observer.js'

type Doc = { gcFilter: (item: { id: number }) => boolean }

export function watch(observer: Observer, onFailed: (error: Error) => void) {
  observer.failed = (error) => onFailed(error)
  // ^ param-mutation
}
export function connect(live: Live, stale: () => void) {
  live.notifyClient = () => stale()
  // ^ param-mutation
}
export function keepDeleted(doc: Doc, from: number) {
  doc.gcFilter = ({ id }) => id >= from
  // ^ param-mutation
}
