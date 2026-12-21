type Kind = 'a' | 'b' | 'c' | 'd' | 'e' | 'f' | 'g' | 'h'

export function describe(input: { kind: Kind; mode: Kind; shape: Kind; x: number; y: number }) {
  const { kind, mode, shape, x, y } = input
  const r0 =
    (kind === 'a' && x > 0 && y > 0) ||
    (kind === 'b' && x < 1 && y < 1) ||
    (kind === 'c' && x > 2 && y > 2) ||
    (kind === 'd' && x < 3 && y < 3) ||
    (kind === 'e' && x > 4 && y > 4) ||
    (kind === 'f' && x < 5 && y < 5) ||
    (kind === 'g' && x > 6 && y > 6) ||
    (kind === 'h' && x < 7 && y < 7)
  const r1 =
    (mode === 'a' && x > 0 && y > 0) ||
    (mode === 'b' && x < 1 && y < 1) ||
    (mode === 'c' && x > 2 && y > 2) ||
    (mode === 'd' && x < 3 && y < 3) ||
    (mode === 'e' && x > 4 && y > 4) ||
    (mode === 'f' && x < 5 && y < 5) ||
    (mode === 'g' && x > 6 && y > 6) ||
    (mode === 'h' && x < 7 && y < 7)
  const r2 =
    (shape === 'a' && x > 0 && y > 0) ||
    (shape === 'b' && x < 1 && y < 1) ||
    (shape === 'c' && x > 2 && y > 2) ||
    (shape === 'd' && x < 3 && y < 3) ||
    (shape === 'e' && x > 4 && y > 4) ||
    (shape === 'f' && x < 5 && y < 5) ||
    (shape === 'g' && x > 6 && y > 6) ||
    (shape === 'h' && x < 7 && y < 7)
  return [r0, r1, r2]
}
