// This overrides any previously set Cache-Control value.
export const header = 'cache-control'
// Track previously managed URL keys so the next write can delete them.
export const managed = new Set<string>()
// Run `git log --follow` to see the commits from before it was moved.
export const command = ['git', 'log', '--follow']
// The peer sends an ack once it was changed by the owner, or tells us that it no longer holds the lease.
export const ack = 'ack'
