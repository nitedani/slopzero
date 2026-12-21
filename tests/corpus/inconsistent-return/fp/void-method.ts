export class Reporter {
  constructor(private readonly write: (line: string) => void) {}
  send(line: string): void {
    if (line) return this.write(line)
    this.write('empty')
  }
}
export function notify(ready: boolean, update: () => void) {
  if (ready) return update()
}
declare function ensure(condition: boolean): asserts condition
export function check(ready: boolean) {
  if (ready) return 1
  ensure(false)
}
