export function sendEmail(
  from: string,
  // ^ stringly-typed-params
  to: string,
  subject: string,
  body: string,
): string {
  return `${from}\n${to}\n${subject}\n${body}`
}

export function scale(count: number, factor: number, offset: number, clamp: number): number {
  // ^ stringly-typed-params
  return Math.min(clamp, count * factor + offset)
}
