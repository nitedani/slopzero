type Host = { meta?: { turn: number } }

export class Game {
  readonly turn: number

  static run(host: Host): Game {
    const game = new Game(host)
    game.run()
    return game
  }

  private constructor(host: Host) {
    const saved = { turn: 0, ...host.meta }
    this.turn = saved.turn
  }

  private run() {}
}
