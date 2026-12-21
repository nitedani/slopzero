export function previewRow(row: HTMLElement) {
  row.classList.add('previewed')
  row.dataset.state = 'open'
}
export function mark(event: Event) {
  event.preventDefault()
  event.target = null
}
interface Record {
  open: boolean
}
export class Table {
  private readonly records = new Map<number, Record>()
  open(index: number, record: Record) {
    this.records.set(index, record)
    record.open = true
  }
}
