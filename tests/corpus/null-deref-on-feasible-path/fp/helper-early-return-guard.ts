interface RunCard {
  id: string
}

function parseRunCard(input: unknown): RunCard | undefined {
  const raw = input
  if (!raw || typeof raw !== 'object' || Array.isArray(raw)) return undefined
  const record = raw as Record<string, unknown>
  if (typeof record['id'] !== 'string') return undefined
  return { id: record['id'] }
}

export function loadRun(ok: boolean, payload: Record<string, unknown>) {
  const output = ok ? payload : undefined
  const card = parseRunCard(output)
  if (!card) return undefined
  return { card, diary: output['diary'] }
}
