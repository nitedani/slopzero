export interface Entry {
  name: string
  title?: string
  // ^ shadow-field-fallback
}

export function heading(entry: Entry) {
  return entry.title || entry.name
  // ^ nullish-default-opportunity
}

export function tooltip(entry: Entry) {
  return entry.title ? entry.title : entry.name
  // ^ nullish-default-opportunity
}
