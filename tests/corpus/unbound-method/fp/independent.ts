class Parser {
  parse(text: string) { return Number(text) }
}
export function numbers(source: string[], parser: Parser) {
  return source.map(parser.parse)
}
export function detach(api: { run(this: void): number }) {
  const read = api.run
  return read()
}
export function lookup(map: Map<string, number>, key: string) {
  const get = map.get
  return get.call(map, key)
}
