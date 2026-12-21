export interface CallContext {
  headers?: Record<string, string>
  httpRequestHeaders?: Record<string, string>
}

export function requestHeaders({ httpRequestHeaders, headers }: CallContext) {
  return httpRequestHeaders ?? headers
}
