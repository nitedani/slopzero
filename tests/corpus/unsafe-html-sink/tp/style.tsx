export function Style({ children }: { children: string }) {
  return <style dangerouslySetInnerHTML={{ __html: children }} />
  // ^ unsafe-html-sink
}

export function Header({ css }: { css: string }) {
  return <Style>{css}</Style>
}
