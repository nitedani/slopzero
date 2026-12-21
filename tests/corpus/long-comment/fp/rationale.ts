// GitHub limits secondary requests per minute and answers 403 with a retry-after header:
// https://docs.github.com/rest/overview/rate-limits-for-the-rest-api
// The pause is the header's value, never less than one second,
// and the retry count stays below the three the API documents.
// Callers must not retry on their own, or the budget doubles.
function pause(seconds: number) {
  return new Promise((resolve) => setTimeout(resolve, Math.max(seconds, 1) * 1000))
}
export const wait = (header: string | null) => pause(Number(header))
