function ok(condition: boolean) { return condition }
export function present(value: string) {
  return ok(value != null)
  // ^ unnecessary-condition
}
