export const isHttp = (url: string) => url.startsWith('http')
export const fenced = (s: string, fence: { char: string }) => s[0] === fence.char
