import { tokens } from './grammar/grammar.js'
import wasm from './grammar/grammar_bg.wasm'

export const parse = (text: string) => tokens(wasm, text)
