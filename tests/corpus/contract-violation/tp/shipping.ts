/**
 * @requires subtotal >= 0 && discount >= 0 && discount <= subtotal
 * @ensures subtotal - discount >= 50 ==> \result === 0 */
// ^ contract-violation
export function shipping(subtotal: number, discount: number) {
  const total = subtotal - discount;
  if (total > 50) return 0;
  return 5;
}
