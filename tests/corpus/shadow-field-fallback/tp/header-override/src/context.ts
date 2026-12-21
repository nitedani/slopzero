export interface CallContext {
  headers?: Record<string, string>
  httpRequestHeaders?: Record<string, string>
  // ^ shadow-field-fallback
}

export function requestHeaders(callContext: CallContext) {
  return callContext.httpRequestHeaders ?? callContext.headers
}
