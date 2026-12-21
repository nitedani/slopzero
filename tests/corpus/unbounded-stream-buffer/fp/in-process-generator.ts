class Changelog {
  private readonly version = '1.0.0'

  async *entries(): AsyncGenerator<string> {
    await Promise.resolve()
    yield `# ${this.version}`
    yield '- fixed'
  }
}

export async function render(): Promise<string> {
  const lines: string[] = []
  for await (const line of new Changelog().entries()) {
    lines.push(line)
  }
  return lines.join('\n')
}
