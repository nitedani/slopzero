function put(slot: Element, html: string): void {
  slot.innerHTML = html
}

function preview() {
  return fetch('/pages/intro.html')
    // ^ then-chain
    .then(res => res.text())
    .then(text => new DOMParser().parseFromString(text, 'text/html').body.innerHTML)
}

export function show(slot: Element): void {
  void preview().then(html => put(slot, html))
}
