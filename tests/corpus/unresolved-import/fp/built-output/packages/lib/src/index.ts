import { parse } from '#parser'

export const first = (text: string) => parse(text)[0]
