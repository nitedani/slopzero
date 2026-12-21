export function load(paths: string[], read: (path: string, done: (text: string) => void) => void, report: (text: string) => void) {
  paths.forEach((path) => {
    read(path, (text) => {
      setTimeout(() => {
        // ^ callback-pyramid
        report(text)
      }, 0)
    })
  })
}
