import { Game } from './game'

export const start = (host: (run: (name: string) => Game) => void) => host(Game.run)
