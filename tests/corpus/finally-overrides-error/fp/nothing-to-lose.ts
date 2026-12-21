export function pick(flag: boolean, items: string[]) {
  let value = 0
  try {
  // ^ unthrowing-try
    value = flag ? 1 : 2
  } finally {
    if (items.length === 0) return value
  }
  return value + 1
}
