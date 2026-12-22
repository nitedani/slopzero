export type Input = string | number
export type Name = 'alice' | 'bob'
type ImportString = 'lazy' | 'eager'
type ImportStringList = ImportString | ImportString[]
export type ImportOption = string | ImportStringList
