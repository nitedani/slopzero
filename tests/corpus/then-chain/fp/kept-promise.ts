declare function track(url: string): Promise<void>
declare function render(): { abort(): void; streamEnd: Promise<void> }
declare function parse(response: Response): Promise<string[]>

export async function fresh(url: string) {
  return await fetch(url).then((response) => response.text()).catch(() => '')
}
export function abortOnEnd() {
  const html = render()
  void html.streamEnd.then(() => html.abort()).finally(() => track('end'))
}
export class Pages {
  private readonly pages = new Map<string, Promise<string[]>>()
  load(name: string) {
    this.pages.set(name, fetch(name).then(parse).then((parts) => parts.slice(1)))
  }
}
