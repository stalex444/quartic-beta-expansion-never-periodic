module

public import Mathlib
public import QuarticEscape.Main

@[expose] public section

/-!
# Proofs of the compared statements

The statements are those of `Challenge.lean`, word for word. The proofs are in
`QuarticEscape.Basic` (the complex place, the digit rule and the tail bound),
`QuarticEscape.Checker` (the certificate checker and its soundness) and `QuarticEscape.Main`
(the certificates and the two theorems).
-/

namespace QuarticTick

/-- For every `m ≥ 2`, the orbit of `1/m` under `x ↦ Int.fract (Q x)` is not eventually periodic. -/
theorem unit_fraction_not_eventually_periodic (Q : ℝ) (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (m : ℕ)
    (hm : 2 ≤ m) :
    ¬ ∃ n p : ℕ, 0 < p ∧
      (fun x : ℝ => Int.fract (Q * x))^[n + p] (1 / (m : ℝ)) =
        (fun x : ℝ => Int.fract (Q * x))^[n] (1 / (m : ℝ)) :=
  QuarticEscape.unit_fractions_not_eventually_periodic hQ h1 m hm

/-- For every rational `r` with `0 < r < 1/5000`, the orbit of `r` under `x ↦ Int.fract (Q x)` is
not eventually periodic. -/
theorem small_rational_not_eventually_periodic (Q : ℝ) (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) (r : ℚ)
    (h0 : 0 < r) (hr : r < 1 / 5000) :
    ¬ ∃ n p : ℕ, 0 < p ∧
      (fun x : ℝ => Int.fract (Q * x))^[n + p] (r : ℝ) =
        (fun x : ℝ => Int.fract (Q * x))^[n] (r : ℝ) :=
  QuarticEscape.small_rationals_not_eventually_periodic hQ h1 r h0 hr

/-- Non-vacuity: the hypotheses `Q⁴ = Q + 1` and `1 < Q` are met by a real number. -/
theorem exists_quartic : ∃ Q : ℝ, Q ^ 4 = Q + 1 ∧ 1 < Q := QuarticEscape.exists_Q

end QuarticTick
