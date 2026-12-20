module
public import QuarticEscape.Checker
@[expose] public section
namespace QuarticEscape

/-!
# Certificates and the main theorems (Stage C)

* `direct_escape`: for `2 ≤ m ≤ 5000` the checker certifies an escape of the complex-place
  orbit of `1/m` (kernel-checked certificates `cert_i`, by `decide +kernel`).
* `small_escape`: every `0 < x < 1/5000` escapes: it runs by pure multiplication until its first
  digit `1`, after which the state lies in the interval and disk certified by `eps_cert`.
* `small_rationals_not_eventually_periodic`, `unit_fractions_not_eventually_periodic`.
-/

/-! ### Certificates -/

/-- The direct certificate for `m ∈ [a, a + n)`. -/
def directOK (a n : ℕ) : Bool :=
  (List.range' a n).all fun m : ℕ => run (U / (m : ℤ)) (cdiv U m) (U / (m : ℤ)) 0 1 300

theorem cert_1 : directOK 2 500 = true := by decide +kernel

theorem cert_2 : directOK 502 500 = true := by decide +kernel

theorem cert_3 : directOK 1002 500 = true := by decide +kernel

theorem cert_4 : directOK 1502 500 = true := by decide +kernel

theorem cert_5 : directOK 2002 500 = true := by decide +kernel

theorem cert_6 : directOK 2502 500 = true := by decide +kernel

theorem cert_7 : directOK 3002 500 = true := by decide +kernel

theorem cert_8 : directOK 3502 500 = true := by decide +kernel

theorem cert_9 : directOK 4002 500 = true := by decide +kernel

theorem cert_10 : directOK 4502 499 = true := by decide +kernel

/-- The certificate for the small-`x` reduction. -/
theorem eps_cert : run 0 (cdiv (2208 * U) 10000) (-U) 0 (cdiv (33 * U) 10000) 300 = true := by
  decide +kernel

lemma of_chunk {a n m : ℕ} (h : directOK a n = true) (h1 : a ≤ m) (h2 : m < a + n) :
    run (U / (m : ℤ)) (cdiv U m) (U / (m : ℤ)) 0 1 300 = true := by
  unfold directOK at h
  rw [List.all_eq_true] at h
  exact h m (List.mem_range'_1.mpr ⟨h1, h2⟩)

lemma direct_cert (m : ℕ) (h2 : 2 ≤ m) (h5 : m ≤ 5000) :
    run (U / (m : ℤ)) (cdiv U m) (U / (m : ℤ)) 0 1 300 = true := by
  by_cases h1 : m < 502
  · exact of_chunk cert_1 (by omega) (by omega)
  by_cases h2 : m < 1002
  · exact of_chunk cert_2 (by omega) (by omega)
  by_cases h3 : m < 1502
  · exact of_chunk cert_3 (by omega) (by omega)
  by_cases h4 : m < 2002
  · exact of_chunk cert_4 (by omega) (by omega)
  by_cases h5 : m < 2502
  · exact of_chunk cert_5 (by omega) (by omega)
  by_cases h6 : m < 3002
  · exact of_chunk cert_6 (by omega) (by omega)
  by_cases h7 : m < 3502
  · exact of_chunk cert_7 (by omega) (by omega)
  by_cases h8 : m < 4002
  · exact of_chunk cert_8 (by omega) (by omega)
  by_cases h9 : m < 4502
  · exact of_chunk cert_9 (by omega) (by omega)
  exact of_chunk cert_10 (by omega) (by omega)

/-! ### The direct case `1/m`, `2 ≤ m ≤ 5000` -/

section main
variable {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q)
include hQ h1

theorem direct_escape (m : ℕ) (h2 : 2 ≤ m) (h5 : m ≤ 5000) :
    ∃ k, 243 / 100 < ‖ys Q (1 / (m : ℝ)) k‖ := by
  have hU := U_pos
  have hm : (0 : ℤ) < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) / m < 1 := by
    rw [div_lt_one hmR]; exact_mod_cast (show 1 < m by omega)
  have f1 := fl_mul_le U m hm
  have f2 := lt_fl_mul U m hm
  have c1 := le_cdiv_mul U m hm
  push_cast at f1 f2 c1
  refine run_sound hQ h1 (1 / (m : ℝ)) (by positivity) hm1 300 _ _ _ _ _ 0 (by norm_num)
    ?_ ?_ ?_ (direct_cert m h2 h5)
  · simp only [Function.iterate_zero, id]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hmR]; exact f1
  · simp only [Function.iterate_zero, id]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hmR]; exact c1
  · have e : ys Q (1 / (m : ℝ)) 0 - cen (U / (m : ℤ)) 0 =
        (((1 / (m : ℝ)) - ((U / (m : ℤ) : ℤ) : ℝ) / U : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [ys, cen]
    rw [e, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos hU, ← abs_mul, abs_of_pos hU]
    have e2 : ((1 / (m : ℝ)) - ((U / (m : ℤ) : ℤ) : ℝ) / U) * U =
        ((U : ℝ) - ((U / (m : ℤ) : ℤ) : ℝ) * m) / m := by
      field_simp
    rw [e2, abs_le]
    push_cast
    constructor
    · rw [le_div_iff₀ hmR]; linarith
    · rw [div_le_iff₀ hmR]; linarith

/-! ### Small starts -/

lemma Q42 : Q ^ 42 < 5000 := by
  have := (Q_bounds hQ h1).2
  calc Q ^ 42 < (122075 / 100000 : ℝ) ^ 42 := pow_lt_pow_left₀ this (by linarith) (by norm_num)
    _ < 5000 := by norm_num

theorem small_escape (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 5000) :
    ∃ k, 243 / 100 < ‖ys Q x k‖ := by
  classical
  have hQ0 : 0 < Q := by linarith
  obtain ⟨Qlo, Qhi⟩ := Q_bounds hQ h1
  have hex : ∃ n : ℕ, 1 ≤ Q ^ (n + 1) * x := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / x) h1
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hx0] at hn
    have : Q ^ n ≤ Q ^ (n + 1) := pow_le_pow_right₀ h1.le (by omega)
    nlinarith
  set K := Nat.find hex with hKdef
  have hK : 1 ≤ Q ^ (K + 1) * x := Nat.find_spec hex
  have hmin : ∀ i < K, Q ^ (i + 1) * x < 1 := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this; exact this
  have hx1' : x < 1 := by linarith
  have claim : ∀ i ≤ K, (tick Q)^[i] x = Q ^ i * x ∧ ys Q x i = sig Q ^ i * (x : ℂ) := by
    intro i
    induction i with
    | zero => intro _; simp [ys]
    | succ i ih =>
      intro hi
      obtain ⟨a, b⟩ := ih (by omega)
      have hlt := hmin i (by omega)
      have hd : dig Q x i = 0 := by
        unfold dig; rw [Int.floor_eq_iff, a]; push_cast
        constructor
        · positivity
        · calc Q * (Q ^ i * x) = Q ^ (i + 1) * x := by ring
            _ < 0 + 1 := by linarith
      refine ⟨?_, ?_⟩
      · rw [iter_succ, hd, a]; push_cast; ring
      · rw [ys, hd, b]; push_cast; ring
  obtain ⟨aK, bK⟩ := claim K le_rfl
  have hKlt : Q ^ K * x < 1 := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0]; simpa using hx1'
    · have := hmin (K - 1) (by omega)
      rwa [show K - 1 + 1 = K by omega] at this
  have hK42 : 42 ≤ K := by
    by_contra hc
    push Not at hc
    have hp : Q ^ (K + 1) ≤ Q ^ 42 := pow_le_pow_right₀ h1.le (by omega)
    have := Q42 hQ h1
    have : Q ^ (K + 1) * x < 1 := by
      calc Q ^ (K + 1) * x ≤ Q ^ 42 * x := mul_le_mul_of_nonneg_right hp hx0.le
        _ < 5000 * (1 / 5000) := mul_lt_mul'' this hx1 (by positivity) hx0.le
        _ = 1 := by norm_num
    linarith
  have hdK : dig Q x K = 1 := by
    unfold dig; rw [Int.floor_eq_iff, aK]; push_cast
    constructor
    · calc (1 : ℝ) ≤ Q ^ (K + 1) * x := hK
        _ = Q * (Q ^ K * x) := by ring
    · have := mul_lt_mul_of_pos_left hKlt hQ0
      linarith
  have aK1 : (tick Q)^[K + 1] x = Q ^ (K + 1) * x - 1 := by
    rw [iter_succ, hdK, aK]; push_cast; ring
  have bK1 : ys Q x (K + 1) = sig Q ^ (K + 1) * (x : ℂ) - 1 := by
    rw [ys, hdK, bK]; push_cast; ring
  -- the conjugate is tiny
  obtain ⟨_, hs⟩ := norm_sig_bounds hQ h1
  set s := ‖sig Q‖ with hsdef
  have hs0 : 0 ≤ s := norm_nonneg _
  have hsQ : s / Q ≤ 10634 / 10000 / (122074 / 100000) := by
    rw [div_le_div_iff₀ hQ0 (by norm_num)]; nlinarith
  have hsQ1 : s / Q ≤ 1 := by
    rw [div_le_one hQ0]; linarith
  have hsQ0 : 0 ≤ s / Q := div_nonneg hs0 hQ0.le
  have p1 : (s / Q) ^ K ≤ (s / Q) ^ 42 := pow_le_pow_of_le_one hsQ0 hsQ1 hK42
  have p2 : (s / Q) ^ 42 ≤ (10634 / 10000 / (122074 / 100000)) ^ 42 :=
    pow_le_pow_left₀ hsQ0 hsQ 42
  have hsplit : s ^ (K + 1) * x = s * (s / Q) ^ K * (Q ^ K * x) := by
    rw [div_pow]; field_simp; ring
  have hsmall : ‖sig Q ^ (K + 1) * (x : ℂ)‖ < 33 / 10000 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, ← hsdef,
      hsplit]
    have q0 : 0 ≤ s * (s / Q) ^ K := mul_nonneg hs0 (pow_nonneg hsQ0 K)
    have q1 : s * (s / Q) ^ K * (Q ^ K * x) ≤ s * (s / Q) ^ K :=
      by nlinarith [mul_le_mul_of_nonneg_left hKlt.le q0]
    have q2 : s * (s / Q) ^ K ≤ 10634 / 10000 * (10634 / 10000 / (122074 / 100000)) ^ 42 :=
      mul_le_mul hs.le (p1.trans p2) (pow_nonneg hsQ0 K) (by norm_num)
    have q3 : (10634 / 10000 : ℝ) * (10634 / 10000 / (122074 / 100000)) ^ 42 < 33 / 10000 := by
      norm_num
    linarith
  -- apply the epsilon certificate at step `K + 1`
  have hU := U_pos
  have c1 := le_cdiv_mul (2208 * U) 10000 (by norm_num)
  have c2 := le_cdiv_mul (33 * U) 10000 (by norm_num)
  push_cast at c1 c2
  have hX0 := (iter_mem Q x hx0.le hx1' (K + 1)).1
  refine run_sound hQ h1 x hx0.le hx1' 300 _ _ _ _ _ (K + 1) (by unfold cdiv U; norm_num)
    ?_ ?_ ?_ eps_cert
  · push_cast; exact mul_nonneg hX0 hU.le
  · rw [aK1]
    have : Q ^ (K + 1) * x - 1 ≤ 2208 / 10000 := by
      have := mul_lt_mul_of_pos_left hKlt hQ0
      have e : Q * (Q ^ K * x) = Q ^ (K + 1) * x := by ring
      linarith
    nlinarith
  · have e : cen (-U) 0 = -1 := by
      apply Complex.ext <;> simp [cen, hU.ne']
    rw [e, bK1, sub_neg_eq_add, sub_add_cancel]
    nlinarith

end main

/-! ### The main theorems -/

/-- **Small rationals.** No rational `0 < r < 1/5000` has an eventually periodic orbit under the
quartic tick `x ↦ frac(Q x)`. -/
theorem small_rationals_not_eventually_periodic {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) :
    ∀ r : ℚ, 0 < r → r < 1 / 5000 → ¬ ∃ n p, 0 < p ∧
      (fun x => Int.fract (Q * x))^[n + p] (r : ℝ) = (fun x => Int.fract (Q * x))^[n] (r : ℝ) := by
  intro r hr0 hr1
  have a : (0 : ℝ) < r := by exact_mod_cast hr0
  have b : (r : ℝ) < 1 / 5000 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hr1
    push_cast at this
    exact this
  exact not_eventually_periodic_of_escape_fract hQ h1 r a.le (by linarith)
    (small_escape hQ h1 r a b)

/-- **Unit fractions.** For every `m ≥ 2`, the orbit of `1/m` under the quartic tick
`x ↦ frac(Q x)` is not eventually periodic. -/
theorem unit_fractions_not_eventually_periodic {Q : ℝ} (hQ : Q ^ 4 = Q + 1) (h1 : 1 < Q) :
    ∀ m : ℕ, 2 ≤ m → ¬ ∃ n p, 0 < p ∧
      (fun x => Int.fract (Q * x))^[n + p] (1 / (m : ℝ)) =
        (fun x => Int.fract (Q * x))^[n] (1 / (m : ℝ)) := by
  intro m hm
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have e : (((1 / (m : ℚ) : ℚ)) : ℝ) = 1 / (m : ℝ) := by push_cast; ring
  rw [← e]
  by_cases h5 : m ≤ 5000
  · refine not_eventually_periodic_of_escape_fract hQ h1 _ ?_ ?_ ?_
    · rw [e]; positivity
    · rw [e, div_lt_one (by linarith)]; linarith
    · rw [e]; exact direct_escape hQ h1 m hm h5
  · apply small_rationals_not_eventually_periodic hQ h1
    · positivity
    · have : (5000 : ℚ) < m := by exact_mod_cast (show 5000 < m by omega)
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

end QuarticEscape
