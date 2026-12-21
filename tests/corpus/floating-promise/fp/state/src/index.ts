import { useState, useCallback } from 'react'

export function usePanel() {
  const [visible, setVisible] = useState(false)
  const open = useCallback(async (): Promise<void> => {
    // ^ async-without-await
    setVisible(true)
  }, [setVisible])
  function show() {
    open()
  }
  return { show, visible }
}
