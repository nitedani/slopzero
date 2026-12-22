function make<T = string>(value: T) {
  return value
}
export const made = make<number>(1)
export const seen = new WeakSet<object>()
export const memo = new WeakMap<object, number>()
export const selection = make<string extends string ? string : number>('ok')
