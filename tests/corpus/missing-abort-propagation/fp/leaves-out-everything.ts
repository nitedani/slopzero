export function makeDisposer(dispose?: () => void, signal?: AbortSignal): () => void {
  if (dispose) signal?.addEventListener('abort', dispose, { once: true })
  return () => dispose?.()
}

export function listen(listener: () => void, signal: AbortSignal) {
  if (!signal.aborted) listener()
  return makeDisposer()
}
