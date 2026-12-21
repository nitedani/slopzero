import type { Node } from 'estree'

export function names(node: Node, element: Element) {
  if (node.type === 'FunctionDeclaration') return 1
  if (node.type === 'FunctionDeclaration') return 2
  if (node.type === 'FunctionDeclaration') return 3
  if (node.type === 'FunctionDeclaration') return 4
  if (node.type === 'FunctionDeclaration') return 5
  element.setAttribute('aria-expanded', 'true')
  element.getAttribute('aria-expanded')
  element.hasAttribute('aria-expanded')
  element.removeAttribute('aria-expanded')
  element.setAttribute('aria-expanded', 'false')
  return 0
}
