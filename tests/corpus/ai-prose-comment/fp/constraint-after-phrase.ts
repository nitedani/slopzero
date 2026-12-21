declare function setFields(path: string, fields: Record<string, unknown>): void
export function update(packageJsonPath: string, fields: Record<string, unknown>) {
  /** Sets the fields `fields` of the package.json `packageJsonPath` (keeping its indentation, and the order of its fields) */
  setFields(packageJsonPath, fields)
}
