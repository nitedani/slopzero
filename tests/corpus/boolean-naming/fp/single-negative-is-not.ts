export interface RenderState {
  isNotFirstRender?: true
  isNotLoaded?: boolean
}

export function init(state: RenderState): boolean {
  const isNotReady = state.isNotLoaded === true
  if (isNotReady) return false
  return Boolean(state.isNotFirstRender)
}
