type Equal<A, B> = [A] extends [B] ? true : false
declare function same<A, B>(equal: Equal<A, B>): void
declare function load(id: number): Promise<string>

async function types() {
  same<Awaited<ReturnType<typeof load>>, string>(true)
  // @ts-expect-error An ID is a number.
  const wrong = load('1')
}
void types
