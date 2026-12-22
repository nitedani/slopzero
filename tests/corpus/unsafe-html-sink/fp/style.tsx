export function Style({ children }: { children: string }) {
  return <style dangerouslySetInnerHTML={{ __html: children }} />
}

function stylesheet(): string {
  return 'body { color: red }'
}

export function Header() {
  return <Style>{stylesheet()}</Style>
}
