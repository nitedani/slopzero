interface Tween {
  then(onFulfilled?: () => void): Promise<void>
  kill(): this
}

export function killAll(tweens: Tween[]): void {
  tweens.forEach((tween) => tween.kill())
}
