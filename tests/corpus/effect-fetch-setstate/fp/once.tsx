import { useEffect, useState } from 'react'

declare function load(): Promise<string>

export function Card() {
  const [text, setText] = useState('')
  useEffect(() => {
    load().then(setText, (error: unknown) => setText(String(error)))
  }, [])
  return <p>{text}</p>
}
