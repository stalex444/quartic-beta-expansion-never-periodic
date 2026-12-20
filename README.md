# The greedy expansion of 1/m in base Q, the real root of x⁴ = x + 1, is never eventually periodic

Let Q ≈ 1.2207 be the real root greater than 1 of x⁴ = x + 1, and let

  T x = Q x − ⌊Q x⌋

be its β-transformation on [0, 1): the greedy algorithm, with digits 0 and 1. This repository
proves, in Lean 4 with Mathlib, that for every integer m ≥ 2 the orbit of 1/m under T is not
eventually periodic. Equivalently, the greedy Q-expansion of 1/m is not eventually periodic. The
same holds for every rational number strictly between 0 and 1/5000.

Q is neither a Pisot nor a Salem number: besides Q, x⁴ − x − 1 has a real root τ ≈ −0.7245 and a
pair of complex roots σ, σ̄ of modulus |σ| ≈ 1.0633 > 1. By Schmidt's theorem (1980) some rational
in [0, 1) must then fail to have an eventually periodic expansion. This entry names infinitely many
such rationals: every 1/m, and every rational strictly between 0 and 1/5000.

## 1. The compared statements (namespace `QuarticTick`)

In Lean, T is written `fun x => Int.fract (Q * x)`, the hypotheses are `Q ^ 4 = Q + 1` and
`1 < Q`, and "the orbit of x is not eventually periodic" is
`¬ ∃ n p, 0 < p ∧ T^[n + p] x = T^[n] x`.

1. `unit_fraction_not_eventually_periodic`: for every m ≥ 2, the orbit of 1/m is not eventually
   periodic.
2. `small_rational_not_eventually_periodic`: for every rational r with 0 < r < 1/5000, the orbit of
   r is not eventually periodic.
3. `exists_quartic`: non-vacuity, a real Q > 1 with Q⁴ = Q + 1 exists.

The word greedy matters. Over a suitable larger digit set every 1/m has an eventually periodic
representation in base Q (Kala and Vávra 2019; see section 4 below).

## 2. The proof

**The complex place.** Let σ be a non-real root of x⁴ − x − 1. For a rational start, every orbit point is a rational
combination x_k = a + bQ + cQ² + eQ³, because T x = Q x − d with d an integer. Write
y_k = a + bσ + cσ² + eσ³ for the same combination at σ. Then y_0 = x_0 and y_(k+1) = σ y_k − d_k,
where d_k = ⌊Q x_k⌋ is the k-th digit. The coordinates are unique because 1, Q, Q², Q³ are
independent over ℚ (x⁴ − x − 1 is irreducible; Selmer's theorem, in Mathlib). In Lean, σ is built
from the second real root τ, found by the intermediate value theorem, through the factorization
x⁴ − x − 1 = (x² − e₁x + e₂)(x² + e₁x + e₁² − e₂) with e₁ = Q + τ and e₂ = Qτ. The bounds
1.0633 < |σ| < 1.0634 are proved.

**The digit rule and the tail bound.** The digits are 0 and 1, and every digit 1 is followed by at
least seven digits 0, because Q⁷(Q − 1) < 1 (`digit_rule`). If the orbit is eventually periodic,
then every |y_k| ≤ 2.43 (`tail_bound`). The reason: if some |y_j| exceeds 2.43, its excess over 2.43
grows by a factor of at least |σ| over one step when the digit d_j is 0, and over the eight steps from a digit d_j = 1 (the 1 and
the seven 0s after it). The block uses |σ|⁷ ≤ 2.43 (|σ|⁸ − 1), the fixed-point form of
1/(|σ| (1 − |σ|⁻⁸)) ≈ 2.4228 ≤ 2.43. The excess is then unbounded, but y takes finitely many values
on a periodic tail. So one |y_k| > 2.43 rules out eventual periodicity
(`not_eventually_periodic_of_escape`).

**The certificates.** Escape is certified by one checker `run`, which works on integers at the scale
2⁶⁴. Its state is an interval holding x_k and a disk holding y_k. At each step it follows every
digit the interval allows and stops on a branch when the disk lies entirely outside the circle of
radius 2.43. Its soundness (`run_sound`) is proved in Lean, with every constant proved: Q to 2⁻⁶⁴,
τ to 35 digits, and the real and imaginary parts of σ to 2⁻⁶⁴. The certificates are checked by
`decide +kernel` (no `native_decide`):

* m = 2, …, 5000: the orbit of 1/m, started from the disk of radius 2⁻⁶⁴ about ⌊2⁶⁴/m⌋/2⁶⁴, which contains 1/m, escapes.
  Nine chunks of 500 values of m and one of 499; every run certifies the escape within 89 steps.
* Every rational x with 0 < x < 1/5000: such an x has at least 42 digits 0 before its first digit 1, because
  1/5000 < Q⁻⁴² (Q⁴² ≈ 4347.4). Right after that digit 1, x lies in [0, Q − 1) and y lies within
  (|σ|/Q)⁴³ Q < 0.0033 of −1. One run from that state escapes on every branch (126 leaves, depth at
  most 116). The run covers all such x at once.

The leaf and depth counts are those of `sanity/run_mirror.py`, an exact Python copy of the checker
(the same integer arithmetic and constants); the Lean proves only that each run returns true.

Statement 2 follows from the second certificate. Statement 1 follows from the first for m ≤ 5000
and from statement 2 for m ≥ 5001.

## 3. What is not claimed

* Nothing about other rationals between 1/5000 and 1. The bound 1/5000 is the range the single run
  was set to cover (at least 42 leading digits 0), not a threshold in the mathematics. A
  computation outside Lean (exact rational coordinates, as in `sanity/escape.py`; included as
  `sanity/fractions_q120.py`) found every reduced fraction p/q in (0, 1) with q < 120 escaping by
  step 72, the latest being 3/11. Whether any
  nonzero rational has an eventually periodic greedy Q-expansion stays open.
* Nothing about other bases. The constants (the digit rule, |σ|, the bound 2.43) are Q's.
* Nothing about other digit sets. Over a suitable finite alphabet of integers (Kala and Vávra 2019, Theorem 1.1) every 1/m has an
  eventually periodic representation in base Q, which is not the greedy one.

## 4. Prior work

* **The method.** The escape argument at the complex place is Akiyama's. In "A family of non-sofic
  beta expansions" (2016), Lemma 2.1, stated for the expansion of 1: if for a conjugate γ with
  |γ| > 1 the image of some point of that orbit exceeds ⌊β⌋/(|γ| − 1), the expansion is not
  eventually periodic; for this Q the threshold is about 15.79. Akiyama uses it to prove (Theorem 1.1) that the root of xⁿ − x − 1 is a
  Parry number only for n = 2, 3; for this Q (n = 4) the expansion of 1 escapes at step 35. This
  entry applies the argument to the points 1/m and to the small rationals, and sharpens the
  threshold to 2.43 with the seven-zeros digit rule. (Akiyama's proof of Theorem 1.1 also uses the
  run of 0s that the Parry condition forces after a 1, in a lower bound rather than in the threshold.)
* **Every rational, in another regime.** Akiyama (1998, Proposition 3) proves that if some conjugate
  has modulus at least β (and the ratio is not a root of unity), then no rational in (0, 1) has a
  periodic greedy expansion (in his usage, eventually periodic). Q is outside that regime: |σ| ≈ 1.0633 < Q. The same paper shows that
  1/5 has a non-periodic expansion in base √2, and remarks that showing the non-periodicity of a
  fixed element of ℚ(β) is an easy task in most cases. The statements here are for every 1/m with m ≥ 2 and for
  every rational in (0, 1/5000).
* **The setting.** For a Pisot number every element of ℚ(β) ∩ [0, 1) has an eventually periodic
  expansion (Bertrand 1977; Schmidt 1980; both known here through quotations). Conversely, if every rational in [0, 1) is eventually
  periodic then β is Pisot or Salem, and if β is an algebraic integer that is neither, the eventually periodic rationals are
  nowhere dense in [0, 1) (Schmidt 1980, as quoted by Charlier, Cisternino and Kreczman, who give a
  new proof in 2024; Adamczewski, Frougny, Siegel and Steiner quote it for purely periodic
  expansions). Nowhere density cannot exclude any single
  1/m, since the points 1/m are themselves nowhere dense. Schmidt's conjecture, that every Salem
  number has the periodicity property, is open.
* **Small rationals.** Adamczewski, Frougny, Siegel and Steiner (2010, Proposition 2.1) prove that if
  β is not a Pisot unit there are arbitrarily small rationals without a purely periodic expansion.
  Statement 2 is stronger for this Q: no rational in (0, 1/5000) has even an eventually periodic one.
* **Contrast, larger digit sets.** Kala and Vávra (2019) prove that every algebraic base with no
  conjugate on the unit circle, Q among them, gives every element of ℚ(β) an eventually periodic
  representation over some finite digit set. Their route is that every 1/n is periodic, through
  β^i ≡ β^j (mod nℤ[β]).
* **Powers of Q.** Hare and Hichri (2026, preprint, Table 3.3) report that every power Q^k is non-Parry; that the same
  holds for the root of xᵈ − x − 1 for every d ≥ 4 is their Conjecture 3.3. Both concern the point 1.
* **Not found.** The search looked for a source proving that 1/m, or any named rational, has a
  non-eventually-periodic greedy expansion in base Q, or in a family of bases containing Q, and found
  none. Schmidt's and Bertrand's papers were known through quotations only; Akiyama 1998 was read in
  the author-hosted copy; Kala and Vávra in part (introduction and statements); of the roughly 230
  papers citing Schmidt, only the titles were scanned. The search was for the statements; it did not
  look separately for earlier uses of the seven-zeros bound.

## 5. Layout

* `Challenge.lean` — the three compared statements, with `sorry`; imports Mathlib only.
* `Solution.lean` — the same statements, proved.
* `QuarticEscape/Basic.lean` — the complex place σ, the digit rule, the tail bound and the escape
  criterion.
* `QuarticEscape/Checker.lean` — the checker `run`, its constants and its soundness `run_sound`.
* `QuarticEscape/Main.lean` — the certificates and the two theorems.
* `QuarticEscape/Controls.lean` — a control, not compared: for the golden ratio, the root greater than 1 of
  x² = x + 1 (the member n = 2 of the same family), the orbit of 1/2 returns after three steps
  (1/2 ↦ φ/2 ↦ (φ − 1)/2 ↦ 1/2). So the hypothesis Q⁴ = Q + 1 is used.
* `sanity/escape.py`, `sanity/escape_output.txt` — an independent check outside Lean with exact
  rational coordinates: every 1/m with m = 2, …, 300 escapes past 2.43 (first escape at most at
  step 65; this is the orbit itself, not the checker's certification depth).
* `sanity/run_mirror.py`, `sanity/run_mirror_output.txt` — the exact Python copy of the checker,
  with the leaf and depth counts quoted in section 2.
* `sanity/fractions_q120.py`, `sanity/fractions_q120_output.txt` — the check of every reduced
  fraction p/q in (0, 1) with q < 120 quoted in section 3.
* `.github/workflows/palomar-preflight.yml` — the registry's mechanical preflight, dispatch-only.
* `comparator.json`, `formalization.yaml`, `BUILD.txt` — the registry configuration, the metadata,
  and the build record with file hashes.

## 6. Build

Lean `v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` (`lean-toolchain`,
`lake-manifest.json`).

```
lake exe cache get
lake build
```

`lake build` builds `QuarticEscape`, `Challenge` and `Solution`. The warnings are the placeholders of
`Challenge.lean`. The compared statements depend on the axioms `propext`, `Classical.choice` and
`Quot.sound` only. The certificates are the slow step: `QuarticEscape.Main` took about six minutes on
the author's machine, nearly all of it kernel time. `BUILD.txt` records the build, the axioms and a
local run of the registry's Comparator.

## 7. Scope: the physical reading

The author's framework, Pisot Dimensional Theory, identifies physical time with the arithmetic of the
plastic number ρ (the real root of x³ = x + 1) and of Q (the companion repository
[arithmetic-of-time](https://github.com/stalex444/arithmetic-of-time/tree/c48eb12817dd1d7ff3dc4d92306c7a4f249e6d7d)).
Its quartic tick is multiplication by Q, a timelike step of the framework's spacetime metric (the
Hessian of the Born potential −log |N|, which equals the trace form at 1; the step's displacement in the
logarithmic chart, log Q, is timelike, while the vector Q itself is null for the trace form, since
Tr Q² = 0), and T is that tick read on [0, 1). The companion entry
[plastic-beta-expansion-clock-periods](https://github.com/stalex444/plastic-beta-expansion-clock-periods/tree/08266d106a35315b437649fba726041114577d7e)
proves the opposite behaviour for the cubic tick: there, every 1/m returns, after exactly the order of
ρ modulo m.

The mathematics behind the comparison is short. Because ⌊Qx⌋ is an integer, T x ≡ Q x modulo ℤ[Q].
Reducing the orbit of 1/m modulo ℤ[Q] gives the orbit of the class of 1/m under multiplication by Q in
(1/m)ℤ[Q]/ℤ[Q], a copy (as a ℤ[Q]-module, through multiplication by m) of the finite ring ℤ[Q]/mℤ[Q]. Q is a unit of ℤ[Q] (its norm is −1), so this
finite clock returns: Q^k ≡ 1 (mod mℤ[Q]) for some k > 0, and then T^k(1/m) − 1/m lies in ℤ[Q]. By
statement 1 that difference is never zero, and the orbit never meets itself, so the orbit visits the
class of 1/m at infinitely many distinct real points. For ρ, each state of the finite clock's cycle
through 1/m has exactly one reading on the real line. For Q, every state has infinitely many, and no
reading repeats. This reformulation is elementary; it is proved here in the text and is not formalized.

In the framework the places of the field carry physical roles: the trace form is the spacetime metric at
the point 1 (its signature, (3, 1) for ℚ(Q), is kernel-checked in
[golden-family-trace-forms](https://github.com/stalex444/golden-family-trace-forms/tree/9528df064df58318213b541048e05ff4c0d9cb67)), and the sign of log |σ| at the complex place,
contraction or expansion, is the boundary between the classical and the quantum. For ρ the complex pair contracts
(|σ| ≈ 0.869), and that contraction, with the integrality of the field norm, is what the companion
entry's proof uses to force the return at exactly the clock time for m ≥ 61 (kernel certificates cover m ≤ 60). For Q the complex pair expands (|σ| ≈ 1.063), on the quantum side
of that boundary, and the proof here uses exactly that expansion: it drives the conjugate value out of
every bound a recurring orbit would need. So, in the framework, the two entries together say that on the
classical side the clock's real reading of every 1/m recurs exactly, and on the quantum side it
never recurs.

Two kinds of statement appear in this section, and the boundary is kept explicit. The theorems are the
compared statements, the lemmas of section 2, the reformulation above and the signature of the trace
form. That physical time is this
arithmetic, and the roles of the places, are identifications of the framework, the same kind of
statement as "the metric tensor is spacetime geometry"; no theorem settles them, and they are
validated the way every physical identification is, through the measured consequences of the
framework they belong to. The mathematics stands regardless.

## 8. Authorship, production and licence

Stephanie Alexander. The Lean was developed with AI assistance (Anthropic Claude, in Claude Code) under
the author's direction. The prior-art check was made in AI-assisted sessions; the builds and a local
run of the registry's Comparator were made on the author's machine. `formalization.yaml`
(`automation`, `review`) gives the account.

Licence: MIT (`LICENSE`).

## References

* B. Adamczewski, C. Frougny, A. Siegel, W. Steiner, Rational numbers with purely periodic
  β-expansion, Bull. London Math. Soc. 42 (2010) 538–552, doi:10.1112/blms/bdq019.
* S. Akiyama, Pisot numbers and greedy algorithm, in Number Theory: Diophantine, Computational and
  Algebraic Aspects (Eger, 1996), de Gruyter, Berlin 1998, 9–22, doi:10.1515/9783110809794.9.
* S. Akiyama, A family of non-sofic beta expansions, Ergodic Theory Dynam. Systems 36 (2016) 343–354,
  doi:10.1017/etds.2014.60.
* A. Bertrand, Développements en base de Pisot et répartition modulo 1, C. R. Acad. Sci. Paris
  Sér. A-B 285 (1977) A419–A421.
* É. Charlier, C. Cisternino, S. Kreczman, On periodic alternate base expansions, J. Number Theory
  254 (2024) 184–198, doi:10.1016/j.jnt.2023.07.008.
* K. G. Hare, H. Hichri, The Parry order of Perron numbers, preprint, arXiv:2603.19554 (2026).
* V. Kala, T. Vávra, Periodic representations in algebraic bases, Monatsh. Math. 188 (2019) 109–119,
  doi:10.1007/s00605-017-1151-x.
* W. Parry, On the β-expansions of real numbers, Acta Math. Acad. Sci. Hungar. 11 (1960) 401–416.
* A. Rényi, Representations for real numbers and their ergodic properties, Acta Math. Acad. Sci.
  Hungar. 8 (1957) 477–493.
* K. Schmidt, On periodic expansions of Pisot numbers and Salem numbers, Bull. London Math. Soc. 12
  (1980) 269–278, doi:10.1112/blms/12.4.269.
