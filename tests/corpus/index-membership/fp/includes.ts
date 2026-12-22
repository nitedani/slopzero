export const has = (items: string[], wanted: string) => items.includes(wanted)
export const position = (items: string[], wanted: string) => items.indexOf(wanted)
export const matches = (text: string) => /literal/.test(text)
