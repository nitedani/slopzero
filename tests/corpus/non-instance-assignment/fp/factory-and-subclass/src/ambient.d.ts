declare class ReadableBase {
  read(): string
}

declare class WritableBase {
  write(chunk: string): boolean
}

declare class Readable extends ReadableBase {}
declare class Writable extends WritableBase {}
declare class Duplex extends ReadableBase implements WritableBase {
  write(chunk: string): boolean
}
declare class Transform extends Duplex {}
declare class PassThrough extends Transform {}

declare class ScrollSmoother {
  static create(opts: { smooth: number }): ScrollSmoother
}

declare class _ScrollSmoother extends ScrollSmoother {}
