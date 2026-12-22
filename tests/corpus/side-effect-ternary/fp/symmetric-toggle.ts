export class Selection {
  private readonly selected = new Set<string>()

  toggle(id: string): void {
    this.selected.has(id) ? this.selected.delete(id) : this.selected.add(id)
  }
}
