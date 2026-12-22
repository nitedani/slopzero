declare function missing(): MissingType
export function read(input: string) {
  const data = missing()
  const real = JSON.parse(input)
  data.load()
  return real
}
