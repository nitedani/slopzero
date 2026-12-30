export const loadMotion = () => import('./motion').then(({ features }) => features)
export const loadAll = () => import('./all').then((all) => all.first)
