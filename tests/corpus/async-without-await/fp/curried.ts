export function task(value: number): () => Promise<number> {
  return async () => value
}
