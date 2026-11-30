import Mathlib

/-!
# OEIS A225518

Source: https://oeis.org/A225518 (OEIS Foundation, CC BY-SA 4.0).
Credit: @bcrowther86-eng

A225518(n), for `n ≥ 0`, is the number of ways to express `2 n + 1` as `p + 8 q` with `p` and `q`
prime, i.e. the number of primes `q` with `8 q < 2 n + 1` such that `2 n + 1 - 8 q` is prime.
Data (from n = 0): 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1, 1, 2, 2, 3, 0, ...
The entry records that, for `n > 8`, `a(12) = a(24) = 0` (that is, `25` and `49` have no such
representation).

Conjecture (the conjecture of A223174 and A223175, to which the entry refers): except `m = 25`
and `m = 49`, every odd number `m > 17` is of the form `p + 8 q` with `p` and `q` prime. In terms
of this sequence: `a(n) > 0` for every `n ≥ 9` with `n ≠ 12` and `n ≠ 24`.

Conventions: a representation is determined by `q` (then `p = 2 n + 1 - 8 q`), so `a(n)` counts
primes `q`; the bound `8 q < 2 n + 1` keeps the subtraction in `ℕ` exact. Since `2 n + 1` is odd
and `8 q` is even, `p` is automatically odd. Checked numerically: the only odd `m` with
`17 < m ≤ 2 000 001` and no representation are `m = 25` and `m = 49`.
-/

namespace OMA.S_oeis_a225518

/-- A225518(n): the number of ways to write `2 n + 1 = p + 8 q` with `p, q` prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 1)).filter
    (fun q => q.Prime ∧ 8 * q < 2 * n + 1 ∧ (2 * n + 1 - 8 * q).Prime)).card

theorem main : ∀ n : ℕ, 9 ≤ n → n ≠ 12 → n ≠ 24 → 0 < a n := by
  sorry

end OMA.S_oeis_a225518
