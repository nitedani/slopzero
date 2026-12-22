class Builder {
  readPackage() {
    return this
  }
  async *write(): AsyncGenerator<string> {
    await Promise.resolve()
    yield 'changelog'
  }
}

export async function generateNotes(): Promise<string> {
  const generator = new Builder().readPackage()
  let out = ''
  for await (const chunk of generator.write()) {
    out += chunk
  }
  return out
}
