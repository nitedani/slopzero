import { child } from './sub/child'
// ^ module-cycle tangle

export const version = () => 1

child()
