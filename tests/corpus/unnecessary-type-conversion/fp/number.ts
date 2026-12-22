export const label = (count: number) => String(count)
export const terminal = (stream: { isTTY: boolean }) => Boolean(stream.isTTY)
