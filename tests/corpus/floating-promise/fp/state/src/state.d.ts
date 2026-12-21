declare module 'react' {
  export function useState<T>(initial: T): [T, (next: T) => void]
  export function useCallback<T>(callback: T, dependencies: unknown[]): T
}
