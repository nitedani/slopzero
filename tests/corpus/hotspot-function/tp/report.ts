export function report(kind: string, count: number, job: Promise<void>) {
  // ^ hotspot-function
  job.catch(() => {})
  // ^ swallowed-error
  if (kind == 'a') job.catch(() => {})
  // ^ loose-equality swallowed-error
  const next = count + 1
  if (next != 3) job.catch(() => {})
  // ^ loose-equality swallowed-error
  return count > 1 ? (count > 2 ? 'many' : 'two') : 'one'
  // ^ nested-ternary
}
