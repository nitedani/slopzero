export interface CallContext {
  headers?: Record<string, string>
  httpRequestHeaders?: Record<string, string>
}

export function requestHeaders(callContext: CallContext) {
  return callContext.httpRequestHeaders ?? callContext.headers
}

export function incomingHeaders(callContext: CallContext) {
  return callContext.httpRequestHeaders
}
