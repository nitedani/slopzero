export interface Reader { read(): number }
// ^ single-implementation-interface
export class Foo implements Reader {
  x = 1
  read() { return this.x }
}
export const detach = (reader: Reader) => reader.read
// ^ unbound-method
export const query = document.querySelector
// ^ unbound-method deprecated-use
export const extract = (api: { run(this: Foo): number }) => api.run
// ^ unbound-method
