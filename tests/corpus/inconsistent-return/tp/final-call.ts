export function find(match: boolean) {
  // ^ inconsistent-return
  if (match) return 1
  console.log('otherwise')
  // ^ console-log
}
export class Reporter {
  read(match: boolean, warn: () => void): number {
    // ^ inconsistent-return
    if (match) return 1
    warn()
  }
}
