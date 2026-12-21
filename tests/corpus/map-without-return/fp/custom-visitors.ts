class Tree {
  children: Tree[] = []
  map(visit: (node: Tree) => void) {
    for (const child of this.children) visit(child)
  }
  every(visit: (node: Tree) => void) {
    this.map((node) => {
      visit(node)
    })
  }
}

interface Walker {
  find(visit: (node: Tree) => void): void
}

export function walk(root: Tree, walker: Walker, log: string[]) {
  root.map((node) => {
    log.push(String(node.children.length))
  })
  const tree = new Tree()
  tree.every((node) => {
    log.push(String(node.children.length))
  })
  walker.find((node) => {
    log.push(String(node.children.length))
  })
}
