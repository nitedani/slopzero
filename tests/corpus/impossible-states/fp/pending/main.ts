import { ask } from './requests'

export function load(key: string): Promise<string> {
  return ask(key, () => Promise.resolve(key))
}
