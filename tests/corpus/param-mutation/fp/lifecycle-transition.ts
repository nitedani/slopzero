interface ClientWire {
  seal(): void
}

export function startHandoff(from: ClientWire, to: ClientWire): ClientWire {
  from.seal()
  return to
}
