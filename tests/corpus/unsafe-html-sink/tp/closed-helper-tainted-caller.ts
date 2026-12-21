function render(html: string): HTMLElement {
  const root = document.createElement('div')
  root.innerHTML = html
  return root
}

export function show(text: string): HTMLElement {
  return render('<p>' + text + '</p>')
  // ^ unsafe-html-sink
}
