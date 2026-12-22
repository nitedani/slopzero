export function draw(x: number, y: number, width: number, height: number, scale: number, angle: number, opacity: number) {
  // ^ too-many-positional
  return x * y * width * height * scale * angle * opacity
}

export function memoize(key: string, version?: number, retries = 0, ttl?: number) {
  // ^ too-many-positional
  return { key, version, retries, ttl }
}
