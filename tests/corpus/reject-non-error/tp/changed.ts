export const replaced = Promise.resolve(1).catch(error => {
// ^ unchecked-rejection-parameter
  error = 'failure'
  return Promise.reject(error)
  // ^ reject-non-error
})
export const unrelated = Promise.resolve(1).catch(() => {
  const reason = 'failure'
  return Promise.reject(reason)
  // ^ reject-non-error
})
