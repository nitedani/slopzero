interface CliIo {
  write(line: string): void
  end(): void
}

export function sendAll(io: CliIo, lines: string[]): void {
  for (const line of lines) io.write(line + '\n')
  io.end()
}
