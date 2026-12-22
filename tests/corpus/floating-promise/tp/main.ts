declare function dispatch(): Promise<void>
declare function startServer(): Promise<void>
startServer()
dispatch()
// ^ floating-promise
