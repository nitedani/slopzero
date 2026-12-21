#!/usr/bin/env node
let failures = 0
function fail() {
  failures++
}
for (const arg of process.argv.slice(2)) {
  if (arg === '--fail') fail()
}
process.exitCode = failures
