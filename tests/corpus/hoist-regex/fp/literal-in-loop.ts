export function findFatal(lines: string[]): string | undefined {
  return lines.find((line) => /^(fatal|error|remote):/i.test(line))
}
