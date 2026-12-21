import { heading, tooltip } from './label'

process.exitCode = heading({ name: 'a', title: 'b' }).length + tooltip({ name: 'c' }).length
