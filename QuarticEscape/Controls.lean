module

public import Mathlib

@[expose] public section

/-!
# Control: the hypothesis `Q⁴ = Q + 1` is used

Not compared. For the golden ratio `φ`, the root of `x² = x + 1` (the member `n = 2` of the same
family `xⁿ = x + 1`, a Pisot number), the orbit of `1/2` under `x ↦ Int.fract (φ x)` returns after
three steps: `1/2 ↦ φ/2 ↦ (φ - 1)/2 ↦ 1/2`. So the conclusion of the first compared statement fails
when `x⁴ = x + 1` is replaced by `x² = x + 1`.
-/

namespace QuarticTick

theorem control_golden_returns (φ : ℝ) (hφ : φ ^ 2 = φ + 1) (h1 : 1 < φ) :
    ∃ n p : ℕ, 0 < p ∧
      (fun x : ℝ => Int.fract (φ * x))^[n + p] (1 / ((2 : ℕ) : ℝ)) =
        (fun x : ℝ => Int.fract (φ * x))^[n] (1 / ((2 : ℕ) : ℝ)) := by
  have h2 : φ < 2 := by nlinarith
  refine ⟨0, 3, by norm_num, ?_⟩
  have e1 : Int.fract (φ * (1 / 2)) = φ / 2 := by
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; ring
  have e2 : Int.fract (φ * (φ / 2)) = (φ - 1) / 2 := by
    have : φ * (φ / 2) = (φ - 1) / 2 + 1 := by linear_combination hφ / 2
    rw [this, Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  have e3 : Int.fract (φ * ((φ - 1) / 2)) = 1 / 2 := by
    have : φ * ((φ - 1) / 2) = 1 / 2 := by linear_combination hφ / 2
    rw [this, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
  simp only [zero_add, Function.iterate_zero, id, Function.iterate_succ, Function.comp_apply]
  push_cast
  rw [e1, e2, e3]

end QuarticTick
