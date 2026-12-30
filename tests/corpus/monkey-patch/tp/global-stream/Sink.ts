export interface Sink {
  write?: (text: string) => void
}

export const send = (sink: Sink, text: string) => sink.write?.(text)
