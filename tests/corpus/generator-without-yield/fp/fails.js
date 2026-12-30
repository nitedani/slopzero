export function failing(error) {
  return (async function* () {
    throw error
  })()
}
