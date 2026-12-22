interface RefObject<T> {
  readonly current: T | null
}

export function safeCasts(
  err: Error,
  obj: { a: number; b: string },
  ref: { current: HTMLDivElement | null },
) {
  const code = (err as NodeJS.ErrnoException).code
  const list = [] as string[]
  const record = {} as Record<string, number>
  const partial = obj as Partial<typeof obj>
  const readonlyArr = (['a', 'b'] as readonly string[]).includes('a')
  const typedRef = ref as RefObject<HTMLDivElement>
  return { code, list, record, partial, readonlyArr, typedRef }
}
