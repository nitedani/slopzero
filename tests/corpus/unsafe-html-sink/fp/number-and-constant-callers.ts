function badge(count: number): string {
  return '<b>' + count + '</b>'
}

export function showCount(items: string[]): HTMLElement {
  const root = document.createElement('div')
  root.innerHTML = badge(items.length)
  return root
}

function render(html: string): HTMLElement {
  const root = document.createElement('div')
  root.innerHTML = html
  return root
}

export function openEmpty(): HTMLElement {
  return render('<ul></ul>')
}

export function openFixed(): HTMLElement {
  return render('<ul><li>one</li></ul>')
}
