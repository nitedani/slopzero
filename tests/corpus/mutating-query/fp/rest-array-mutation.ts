export function getProp(prop: string, ...args: [Record<string, unknown>, boolean]): unknown {
  if (prop === 'internal') {
    args[1] = true
    return args[0]
  }
  return args[0][prop]
}
