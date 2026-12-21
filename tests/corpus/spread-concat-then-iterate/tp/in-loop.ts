export function positives(groups: number[][], extra: number[]): number[][] {
  const out: number[][] = []
  for (const group of groups) {
    out.push([...group, ...extra].filter(n => n > 0))
    // ^ spread-concat-then-iterate
  }
  return out
}
