# Verify a change

```sh
slopzero --diff main
```

Start with the automatic checks. They follow values through calls and imports, so a change to an argument can expose a null dereference in an unchanged file. Add a contract when the correct answer depends on a business rule. Use a model when the order of calls matters.

## Check a function

Save this as `shipping.ts`. Orders qualify for free shipping when the discounted total reaches 50.

```ts
/**
 * @requires subtotal >= 0 && discount >= 0 && discount <= subtotal
 * @ensures subtotal - discount >= 50 ==> \result === 0
 */
export function shipping(subtotal: number, discount: number) {
  const total = subtotal - discount;
  if (total > 50) return 0;
  return 5;
}
```

```sh
slopzero --only contract-violation .
```

The counterexample shows the order at the cutoff.

```text
P1[contract-violation]: shipping violates `@ensures subtotal - discount >= 50 ==> \result === 0`: subtotal = 50, discount = 0 -> \result = 5
```

Change `total > 50` to `total >= 50` and run the command again. Add `shipping(20, 25)` to see a precondition failure at the call. The trace points to the declaration, including when the caller imports the function.

Each `@requires` limits the inputs to the function. Every `@ensures` must hold on each normal return. Use `\result` for the return value and `\old(expr)` for the value of an expression on entry. Write the clauses above a function, method or arrow, or at the start of its body. Nested functions can have their own contracts.

```ts
export function debit(account: { balance: number }, amount: number) {
  //@ requires amount >= 0 && amount <= account.balance
  //@ ensures account.balance === \old(account.balance) - amount
  account.balance -= amount;
  //@ assert account.balance >= 0
  return account.balance;
}
```

Use `==>` for “implies” and `<==>` for “if and only if”. Both group from the right. Combine comparisons with `&&`, `||` and `!`. Expressions can use arithmetic, ternaries, `typeof`, `in`, fields, indexing, `.length`, string methods (`startsWith`, `endsWith`, `includes`) and `Math.min`, `max`, `abs`, `floor`, `ceil` and `trunc`.

For an array, `forall(i, 0, items.length, items[i] >= 0)` checks every element. Use `exists` to require at least one match. Both take an inclusive lower bound and an exclusive upper bound.

## Check a loop or recursive call

Place the invariant immediately before the loop. It must hold on entry and after each step, including the update in a `for` loop. After a normal exit, the checker can use the invariant together with the false loop condition.

```ts
/** @requires n >= 0 && n % 1 === 0
 *  @ensures \result === n */
export function count(n: number) {
  let i = 0;
  //@ loopInvariant 0 <= i && i <= n
  //@ decreases n - i
  while (i < n) i++;
  return i;
}
```

Try `i += 2`. For `n = 1`, the first step overshoots. A decreasing measure must stay nonnegative and fall strictly on each back edge. Put `@decreases n` on a recursive function to check the same condition at recursive calls. Use an integer measure to rule out an infinite descent through fractions.

A finding includes a concrete input. A clean run means the checker found no counterexample. Linear constraints use rational arithmetic. Nonlinear expressions, strings and collections use bounded search. Unsupported operations and limits on paths, recursion or replay can leave cases open.

## Check a sequence of actions

Keep the pricing contract next to the checkout state. Here an order can be submitted once and must eventually ship. The price calculation has its own contract so you can change the discount without changing the model.

```ts
/** @requires cents >= 0 && discount >= 0 && discount <= cents
 *  @ensures \result === cents - discount */
export function price(cents: number, discount: number) {
  return cents - discount;
}

let pending = false;
let shipped = false;

export function submit(cents: 20 | 50, discount: 0 | 5) {
  if (pending || shipped) return;
  pending = true;
  return price(cents, discount);
}

/** @fair */
export function dispatch() {
  if (!pending) return;
  pending = false;
  shipped = true;
}

/** @invariant */
function consistent() { return !(pending && shipped); }

/** @eventually */
function delivered() { return shipped; }
```

Run `slopzero` on the file. Remove `pending = false` to see the sequence that breaks `consistent`. Use `@fair` only when the system eventually runs an action that stays enabled. A retry that can run forever may otherwise keep an order pending.

| Question | Annotation |
|---|---|
| Is each reachable state valid? | `@invariant` on a Boolean function |
| Is each transition valid? | `@always` on a predicate such as `(prev) => count >= prev.count` |
| Must a condition become true? | `@eventually` on a Boolean function |
| Can the model get stuck? | `@noDeadlock` on the model’s state declaration to flag states with no progress |
| Which states or steps belong in the model? | `@constraint` filters states and `@actionConstraint` filters transitions |
| Which states can share a search key? | `@view` returns the key. `@symmetric` marks a union of interchangeable string literals |
| Does an implementation follow a simpler model? | `@refines ./abstract.tla.ts` on a function returning the abstract state |

Keep the state space small. Use literal unions for action arguments, such as `amount: 1 | 2`. A constraint removes cases from the search, so keep the property you want checked in an invariant.

- At module scope, export the actions and keep the properties near the state.
- Inside a function or factory, put the property in the closure that owns the state. In a React component, it can read a `useState` value while handlers call its setter.
- For async actions, check the state across `await` and `setTimeout` interleavings. A trace can show another action running before a continuation.
- For a separate model, put the state and exported actions in a `*.tla.ts` file. Import local helpers and use the same property tags.

## Review a patch

```sh
slopzero --diff origin/main...HEAD --fail-on p2
slopzero --format html > report.html
slopzero --fix --dry-run
slopzero --patch fixes.patch
git apply --check fixes.patch
```

The diff command reviews committed changes. Open the [HTML report](cli.md#reviewing-html) to read each file’s patch and issues. The planner checks the combined edits in memory. Selecting a subset can leave out a related change in another file.

Apply the reviewed patch with `git apply fixes.patch` or use `slopzero --fix` to write the verified edits directly. Run your tests and `slopzero --diff main` again. Keep the failing input as a regression case when you fix a contract by hand.

For a coding agent, share the HTML report and read its [embedded JSON](cli.md#reading-the-report-from-a-program-or-ai-agent). Ask the agent to reproduce the input, explain the failed condition and check the same input after the edit.
