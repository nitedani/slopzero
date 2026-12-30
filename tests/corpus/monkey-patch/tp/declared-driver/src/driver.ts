/** The part of the driver's client that is used here. */
export type Client = { query: (text: string) => Promise<unknown>; end?: () => Promise<void> }
