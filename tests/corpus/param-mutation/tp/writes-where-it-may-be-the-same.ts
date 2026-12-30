export function readList(value: unknown[], fresh: unknown[] | undefined): number {
  let output = value
  if (fresh) output = [...fresh]
  output[0] = 1
  // ^ param-mutation
  return output.length
}
