export function Section(count: number, theme: string) {
  return <section>{count}{Card(count + 1, theme)}</section>
}

function Card(count: number, theme: string) {
  return <article>{count}{Button(count * 2, theme)}</article>
}

function Button(count: number, theme: string) {
  return <button>{count}{Paint(theme)}</button>
}

function Paint(theme: string) {
  return <span>{theme === 'dark' ? '#000' : '#fff'}</span>
}
