type Page = { id: string; data?: unknown }
type Hook = (page: Page) => Promise<{ data: unknown }>

export async function getPage(page: Page, hooks: Hook[]) {
  // ^ mutating-query
  for (const hook of hooks) await runHook(page, hook)
  // ^ await-in-loop
  return page
}

async function runHook(page: Page, hook: Hook) {
  Object.assign(page, await hook(page))
}
