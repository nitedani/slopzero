import { cpSync } from 'node:fs'

for (const file of ['grammar.js', 'grammar_bg.wasm']) cpSync(`node_modules/grammar/${file}`, `dist/grammar/${file}`)
