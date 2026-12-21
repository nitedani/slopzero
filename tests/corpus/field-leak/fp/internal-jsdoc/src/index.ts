import { Channel } from './channel'

export function register(ch: Channel) {
  return ch._register()
}
