declare function ensure(condition: boolean): asserts condition
export function validate(value: string) {
  ensure(value != null)
}
