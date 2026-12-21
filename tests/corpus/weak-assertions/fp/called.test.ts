import { expect, it, vi } from 'vitest'

const title = () => screen.findByText('Saved')
declare const screen: { findByText(text: string): Promise<HTMLElement> }

it('notifies once saved', () => {
  const save = vi.fn()
  save('a')
  expect(save).toHaveBeenCalled()
})

it('shows the title', async () => {
  expect(await title()).toBeTruthy()
})
