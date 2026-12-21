import { requestHeaders } from './context'

process.exitCode = requestHeaders({ headers: { a: '1' }, httpRequestHeaders: new Map() }) ? 0 : 1
