export interface Timeline extends PromiseLike<number> {
  stop(): void
}
export function stop(timeline: Timeline) {
  if (timeline) timeline.stop()
  // ^ unnecessary-condition
}
