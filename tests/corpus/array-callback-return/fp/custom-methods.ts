class Cursor {
  rows: number[] = []
  some(visit: (row: number) => void) {
    for (const row of this.rows) visit(row)
  }
  find(visit: (row: number) => void) {
    this.some((row) => {
      if (row > 1) visit(row)
    })
  }
}

export function scan(cursor: Cursor, out: number[]) {
  cursor.some((row) => {
    if (row > 1) out.push(row)
  })
}
