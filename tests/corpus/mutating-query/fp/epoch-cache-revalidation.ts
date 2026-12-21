const outputs = new Map<string, string>()
// ^ module-state
let outputsDrops = 0
// ^ module-state

export function getOutputs(state: { drops: number }): Map<string, string> {
  if (outputsDrops !== state.drops) {
    outputs.clear()
    outputsDrops = state.drops
  }
  return outputs
}
