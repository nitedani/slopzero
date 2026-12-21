declare function fixItem(id: string): Promise<void>
declare function cleanup(): void

test('resolves without rejecting', async () => {
  const id = 'item-1'
  try {
    await fixItem(id)
  } finally {
    cleanup()
  }
})
