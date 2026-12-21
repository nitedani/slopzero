interface Service { run(): void }
declare function create(): Service
export interface Endpoint extends Service {}
export class Endpoint {
  constructor() {
    return create()
  }
}

declare function point(): { x: number }
export class Point {
  x = 0
  constructor() {
    return point()
  }
}
