export class Game {
  static run(name: string): Game {
    const game = new Game(name)
    game.run()
    return game
  }

  private constructor(readonly name: string) {}

  private run() {}
}
