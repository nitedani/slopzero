export interface User {
  id: string
  name: string
  password: string
  salt: string
  token: string
  secret: string
}

export function publicUser(user: User) {
  const { password: _password, salt: _salt, token: _token, secret: _secret, ...rest } = user
  // ^ dto-strip
  return rest
}
