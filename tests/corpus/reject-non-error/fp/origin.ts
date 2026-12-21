export const forwarded = Promise.resolve(1).catch(error => Promise.reject(error))
// ^ unchecked-rejection-parameter
export const aliased = Promise.resolve(1).then(undefined, error => {
  // ^ unchecked-rejection-parameter
  const original = error
  // ^ unsafe-any-leak
  return Promise.reject(original)
})
