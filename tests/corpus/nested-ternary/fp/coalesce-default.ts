export function reason(stop: { why: string } | undefined, discardedBy: string | undefined) {
  return discardedBy ?? (stop?.why === 'ended' ? 'body' : 'server')
}
