module

public import Mathlib

@[expose] public section

/-!
# The greedy expansions of `1/m` in base `Q`, the real root of `x⁴ = x + 1`, are never eventually periodic

This file compares exactly these three statements. Let `Q ≈ 1.2207` be the real root greater than 1
of `x⁴ = x + 1`, and let `T x = Q x - ⌊Q x⌋` be its β-transformation (the greedy algorithm, digits
0 and 1), written below with `Int.fract`. An orbit of `T` from `x` is eventually periodic when
`T^(n+p) x = T^n x` for some `n` and some `p > 0`; for `x` in `[0, 1)` this says that the greedy
`Q`-expansion of `x` is eventually periodic.

1. `unit_fraction_not_eventually_periodic`: for every integer `m ≥ 2`, the orbit of `1/m` under `T`
   is not eventually periodic.
2. `small_rational_not_eventually_periodic`: for every rational `r` with `0 < r < 1/5000`, the orbit
   of `r` under `T` is not eventually periodic.
3. `exists_quartic`: non-vacuity; a real number `Q > 1` with `Q⁴ = Q + 1` exists.

The hypotheses `Q ^ 4 = Q + 1` and `1 < Q` determine `Q`. The word greedy matters: over a larger
digit set every `1/m` has an eventually periodic representation in base `Q` (Kala and Vávra 2019).
-/

namespace QuarticTick

/-- For every `m ≥ 2`, the orbit of `1/m` under `x ↦ Int.fract (Q x)` is not eventually periodic. -/
theorem unit_fraction_not_eventually_periodic (Q : ℝ) (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (m : ℕ)
    (hm : 2 ≤ m) :
    ¬ ∃ n p : ℕ, 0 < p ∧
      (fun x : ℝ => Int.fract (Q * x))^[n + p] (1 / (m : ℝ)) =
        (fun x : ℝ => Int.fract (Q * x))^[n] (1 / (m : ℝ)) := by
  sorry

/-- For every rational `r` with `0 < r < 1/5000`, the orbit of `r` under `x ↦ Int.fract (Q x)` is
not eventually periodic. -/
theorem small_rational_not_eventually_periodic (Q : ℝ) (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (r : ℚ)
    (h0 : 0 < r) (hr : r < 1 / 5000) :
    ¬ ∃ n p : ℕ, 0 < p ∧
      (fun x : ℝ => Int.fract (Q * x))^[n + p] (r : ℝ) =
        (fun x : ℝ => Int.fract (Q * x))^[n] (r : ℝ) := by
  sorry

/-- Non-vacuity: the hypotheses `Q⁴ = Q + 1` and `1 < Q` are met by a real number. -/
theorem exists_quartic : ∃ Q : ℝ, Q ^ 4 = Q + 1 ∧ 1 < Q := by
  sorry

end QuarticTick
