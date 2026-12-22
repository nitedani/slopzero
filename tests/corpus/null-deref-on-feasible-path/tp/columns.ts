import assert from 'node:assert'

export function columns(items: { level: number; starts: boolean }[]) {
  let column: { rows: number[] }
  let top: boolean | undefined
  items.forEach(item => {
    if (item.level === 1) top = true
    assert(top !== undefined)
    if (item.starts) {
      column = { rows: [] }
    } else {
      column.rows.push(item.level)
      // ^ null-deref-on-feasible-path
    }
  })
}
