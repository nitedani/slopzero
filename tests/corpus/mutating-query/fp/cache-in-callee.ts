type Entry = { kind: string }

export class Table {
  private readonly types = new Map<string, string>()

  constructor(private readonly entries: Record<string, Entry>) {}

  get(ref: string): string {
    const known = this.types.get(ref)
    if (known) return known
    const type = this.entries[ref].kind.toUpperCase()
    this.types.set(ref, type)
    return type
  }

  getOptional(ref: string | undefined): string | undefined {
    if (ref === undefined) return undefined
    return this.get(ref)
  }

  getAll(refs: string[]): string[] {
    return refs.map((ref) => this.get(ref))
  }
}

function getOrCreate<Key, Value>(map: Map<Key, Value>, key: Key, create: () => Value): Value {
  const existing = map.get(key)
  if (existing !== undefined) return existing
  const created = create()
  map.set(key, created)
  return created
}

export class Files {
  private readonly libraryFiles = new Map<string, boolean>()

  isOfLibrary(file: string): boolean {
    return getOrCreate(this.libraryFiles, file, () => file.includes('/lib.'))
  }
}

type Item = { kind: 'one' | 'many'; ref: number; refs: number[] }
type Parts = { first: ListOf[]; rest: ListOf | undefined }

export class ListOf {
  constructor(private readonly read: () => Parts) {}

  size(): number {
    return this.read().first.length
  }
}

export class Lists {
  private readonly lists = new Map<number, ListOf>()

  constructor(private readonly items: Item[]) {}

  get(ref: number): ListOf {
    const known = this.lists.get(ref)
    if (known) return known
    const list = this.make(this.items[ref])
    this.lists.set(ref, list)
    return list
  }

  getNamed(name: string): ListOf {
    return this.get(name.length)
  }

  private make(item: Item): ListOf {
    const all = this.getAll(item.refs)
    return new ListOf(() => ({ first: all, rest: this.getOptional(item.ref) }))
  }

  private getOptional(ref: number | undefined): ListOf | undefined {
    if (ref === undefined) return undefined
    return this.get(ref)
  }

  private getAll(refs: readonly number[]): ListOf[] {
    return refs.map((ref) => this.get(ref))
  }
}
