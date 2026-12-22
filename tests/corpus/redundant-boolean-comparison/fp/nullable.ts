export const on = (flag: boolean | undefined) => flag === true
export const off = (flag: boolean) => !flag
declare global { var devMode: boolean }
export const production = globalThis.devMode === false
export const allowed = (options?: { enabled?: boolean }) => options?.enabled !== false
export const enabled = (value: unknown) => value === true
