class CustomWritable implements Writable {
  write(_chunk: string): boolean {
    return true
  }
}

function pipeToWritable(target: Writable): boolean {
  return target.write('ok')
}

function readFromReadable(source: Readable): string {
  return source.read()
}

export function run(passThrough: PassThrough): [boolean, boolean, string, _ScrollSmoother] {
  const custom = new CustomWritable()
  const smoother: _ScrollSmoother = ScrollSmoother.create({ smooth: 0 })
  return [pipeToWritable(passThrough), pipeToWritable(custom), readFromReadable(passThrough), smoother]
}
