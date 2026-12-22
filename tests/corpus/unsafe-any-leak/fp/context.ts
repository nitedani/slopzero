declare function create(): MissingStore
export const store = create()((set) => () => set({ active: true }))
export const plugin: MissingPlugin = {
  transform(code) { return code.trim() },
  load: (id) => id.path
}
