export const field = document.getElementById('email') as HTMLInputElement
export const section = document.querySelector('.section') as HTMLElement
export const target = (event: Event) => event.target as Element
export function keys<K extends string>(data: Record<K, number>) {
  return Object.keys(data) as K[]
}
export function entries<K extends string>(data: Record<K, number>) {
  return Object.entries(data) as [K, number][]
}
declare global {
  namespace NodeJS { interface ErrnoException extends Error { code?: string } }
}
export function load(run: () => void) {
  try {
    run()
  } catch (err) {
    return (err as NodeJS.ErrnoException).code
  }
  return 'OK'
}
