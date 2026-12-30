import type { CSSProperties } from 'react'

export function Cursor({ x, y }: { x: number; y: number }) {
  return <i style={{ '--x': x, '--y': y } as CSSProperties} />
}
export function copyOf(body: HTMLElement) {
  return body.cloneNode(true) as HTMLElement
}
