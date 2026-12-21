declare function missing(): MissingType
export function read(input: string) {
  const data = missing()
  const real = JSON.parse(input)
  // ^ unsafe-any-leak
  data.load()
  return real
  // ^ unsafe-any-leak
}
