export function measure(element: { offsetWidth: number }) {
  void element.offsetWidth
  // ^ meaningless-void
}
