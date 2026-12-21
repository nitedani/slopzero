export const port = (raw?: string) => raw || '80'
export const limit = (raw?: number) => raw || 10
export const enabled = (raw: boolean | undefined, fallback: boolean) => raw || fallback
export const size = (raw?: bigint) => raw || 1n
