import { spawn as nodeSpawn } from 'node:child_process'
import { parse as parseUrl } from 'node:path'
export const run = (command: string) => nodeSpawn(command)
export const base = (path: string) => parseUrl(path).base
import type { ClientRoutes as Routes } from './routes'
export type Table = Routes
