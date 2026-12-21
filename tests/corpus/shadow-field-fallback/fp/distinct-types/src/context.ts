export interface CallContext {
  headers?: Record<string, string>
  httpRequestHeaders?: Map<string, string>
}

export function requestHeaders(callContext: CallContext) {
  return callContext.httpRequestHeaders ?? callContext.headers
}
