interface Schema<Input = unknown> {
  readonly '~standard': Schema.Props<Input>
}
declare namespace Schema {
  interface Props<Input> {
    readonly version: 1
    readonly validate: (value: Input) => boolean
  }
}

class Text implements Schema<string> {
  readonly '~standard' = { version: 1, validate: (value: string) => value !== '' } as const
}

export const check = (schema: Schema<string> = new Text()) => schema['~standard'].validate('a')
