declare function save(): Promise<void>
export function run() {
  void save()
}
declare function runTask(): void
export const callback = () => void runTask()
