import type { Scope } from './scope'

export function badge(scope: Scope): string | undefined {
  return scope === 'team' ? 'T' : scope === 'org' ? 'O' : undefined
}

export function priority(scope: Scope): number {
  return scope === 'team' ? 2 : scope === 'org' ? 3 : 1
}
