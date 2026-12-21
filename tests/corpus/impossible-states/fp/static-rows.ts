interface Row {
  label: string
  hint?: string
  url?: string
}

const ROWS: Row[] = [
  { label: 'Docs', url: 'https://example.com' },
  { label: 'Status', hint: 'beta' },
]

export function labels(): string[] {
  return ROWS.map((row) => row.hint ?? row.url ?? row.label)
}
