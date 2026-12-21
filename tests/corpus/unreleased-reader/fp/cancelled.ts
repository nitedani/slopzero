export async function first(stream: ReadableStream<string>) {
  const reader = stream.getReader()
  const { value } = await reader.read()
  await reader.cancel()
  return value
}
