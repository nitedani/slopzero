import { incomingHeaders, requestHeaders } from './context'

const both = { headers: { a: '1' }, httpRequestHeaders: { b: '2' } }
process.exitCode = [requestHeaders(both), requestHeaders({}), incomingHeaders(both), requestHeaders({ headers: {} })].length
