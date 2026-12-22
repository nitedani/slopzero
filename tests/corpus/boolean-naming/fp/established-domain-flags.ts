export function checkFlags(noProject: boolean, noEmit: boolean, noColor: boolean, noCache: boolean, noPoll: boolean) {
  return !noProject && !noEmit && !noColor && !noCache && !noPoll
}
