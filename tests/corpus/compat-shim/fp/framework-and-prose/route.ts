function handler(request: Request) {
  return new Response(request.url)
}
export { handler as GET, handler as POST }
// Copying is generally safer: APIs are typically backwards-compatible.
export const copy = true
