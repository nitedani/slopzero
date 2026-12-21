import { requestHeaders } from './context'

process.exitCode = requestHeaders({ headers: { a: '1' }, httpRequestHeaders: { b: '2' } }) ? 0 : 1
