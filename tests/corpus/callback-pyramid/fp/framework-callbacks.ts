declare function useEffect(effect: () => void, deps: unknown[]): void
declare function useState<T>(initial: T): [T, (update: (previous: T) => T) => void]
declare function save(item: string): Promise<void>

export function track(items: string[]) {
  const [count, setCount] = useState(0)
  useEffect(() => {
    items.forEach((item) => {
      void save(item).then(() => {
        console.warn(item)
      })
    })
  }, [items])
  items.forEach((item) => {
    void save(item).then(() => {
      setCount((previous) => {
        return previous + item.length
      })
    })
  })
  return count
}
export function wait(read: (done: (text: string) => void) => void, paths: string[]) {
  return paths.map((path) => {
    return new Promise<string>((resolve) => {
      read((text) => {
        resolve(path + text)
      })
    })
  })
}
