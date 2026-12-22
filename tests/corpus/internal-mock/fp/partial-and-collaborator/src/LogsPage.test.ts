import { renderLogs } from './LogsPage'

vi.mock('./hooks', async (importOriginal) => ({
  ...(await importOriginal<typeof import('./hooks')>()),
  useWaiting: () => 2,
}))

test('renders logs with collaborator hook overridden', () => {
  expect(renderLogs()).toBe('waiting:2')
})
