export const field = document.getElementById('email') as HTMLInputElement
// ^ type-assertion
export const section = document.querySelector('.section') as HTMLElement
// ^ type-assertion
export const target = (event: Event) => event.target as Element
// ^ type-assertion
export function keys<K extends string>(data: Record<K, number>) {
  return Object.keys(data) as K[]
  // ^ type-assertion
}
export function entries<K extends string>(data: Record<K, number>) {
  return Object.entries(data) as [K, number][]
  // ^ type-assertion
}
declare global {
  namespace NodeJS { interface ErrnoException extends Error { code?: string } }
}
export function load(run: () => void) {
  try {
    run()
  } catch (err) {
    return (err as NodeJS.ErrnoException).code
    // ^ type-assertion
  }
  return 'OK'
}
