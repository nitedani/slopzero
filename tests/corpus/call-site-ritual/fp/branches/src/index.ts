const roles = { local: '', session: '' }
// ^ module-state

function setLocal(role: string) {
  roles.local = role
}
function setForGood(role: string) {
  roles.session = role
}

export function changeRole(role: string, isLocal: boolean) {
  if (isLocal) setLocal(role)
  else setForGood(role)
}
export function takeRole(role: string | null) {
  if (role === null) return setLocal('none')
  setForGood(role)
}
export function copyRole(kind: 'local' | 'session', role: string) {
  switch (kind) {
    case 'local':
      setLocal(role)
      break
    case 'session':
      setForGood(role)
      break
  }
}
export const current = () => roles
