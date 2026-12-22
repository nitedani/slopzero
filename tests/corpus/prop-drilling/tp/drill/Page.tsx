import { Section } from './Section'

export function Page(title: string, theme: string) {
  // ^ prop-drilling
  return <main>{title}{Layout(title, theme)}</main>
}

function Layout(title: string, theme: string) {
  return <div>{title}{Section(title.length, theme)}</div>
}
