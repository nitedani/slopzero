type Named = {
  readonly label: string
}

export class Directory implements Named {
  readonly label = 'directory'
  private readonly rooms = new Map<string, number>()

  async size(id: string) {
    // ^ async-without-await
    return this.rooms.get(id) ?? 0
  }
}
