export function drawLabel(text: string, font: Font, color: Color, weight: number): string {
  // ^ data-clump
  return `${text}:${font.family}:${color.hex}:${weight}`
}

export function measureLabel(text: string, font: Font, color: Color, weight: number): number {
  return text.length * font.width + color.alpha + weight
}

export function cacheKey(text: string, font: Font, color: Color, weight: number): string {
  return `label:${text}:${font.width}:${color.alpha}:${weight}`
}

export interface Font {
  family: string
  width: number
}

export interface Color {
  hex: string
  alpha: number
}
