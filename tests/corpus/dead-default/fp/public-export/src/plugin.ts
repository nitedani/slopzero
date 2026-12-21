export function createPlugin(options: { outDir?: string } = {}): string {
  return options.outDir ?? 'dist'
}
