declare function missing(): MissingType
export function read() {
  const data = missing()
  return data.load()
}
