export function measure(element: HTMLElement) {
  void element.offsetWidth
  void element.scrollTop
  void element.getBoundingClientRect()
}
