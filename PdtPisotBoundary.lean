module
public import Mathlib

@[expose] public section
/-!
# PdtPisotBoundary — the non-real roots of `x³ − x − 1` lie inside the unit circle

* `cubic_conj_norm_lt_one`: every non-real root `z` of `x³ − x − 1` has `‖z‖ < 1`
  (indeed `‖z‖ = ρ^(−1/2) ≈ 0.8688`), so `ρ` is a Pisot number.

It does not prove Siegel's minimality of `ρ`.

## Method (elementary, self-contained)

For a non-real root `z`, write `σ = z + conj z` and `s = z · conj z = ‖z‖²`,
both real, with `s > 0`. The conjugate pair `{z, conj z}` satisfies the Vieta
quadratic `z² = σ·z − s`. Reducing the defining equation modulo this quadratic
and matching the (real) coefficients of the ℝ-linearly-independent `{1, z}`
yields `s³ + s² = 1`, hence `s < 1`. No Pisot theory, no root-finding, no
`Polynomial` API.
-/

namespace PDT

noncomputable section
open Complex

/-- Every non-real root `z` of `x³ − x − 1` has `‖z‖ < 1`: the non-real roots lie inside
the unit circle, so `ρ` is a Pisot number. -/
theorem cubic_conj_norm_lt_one (z : ℂ) (hz : z ^ 3 = z + 1) (him : z.im ≠ 0) :
    ‖z‖ < 1 := by
  have hz0 : z ≠ 0 := by intro h; apply him; rw [h]; simp
  have hc : (starRingEnd ℂ) z ^ 3 = (starRingEnd ℂ) z + 1 := by
    have h := congrArg (starRingEnd ℂ) hz
    simpa [map_add, map_pow, map_one] using h
  set σ : ℝ := 2 * z.re with hσ
  set s : ℝ := normSq z with hs
  have hspos : 0 < s := by rw [hs]; exact normSq_pos.mpr hz0
  have hsum : z + (starRingEnd ℂ) z = (σ : ℂ) := by rw [add_conj, hσ]
  have hprod : z * (starRingEnd ℂ) z = (s : ℂ) := by rw [mul_conj, hs]
  have hquad : z ^ 2 = (σ : ℂ) * z - (s : ℂ) := by rw [← hsum, ← hprod]; ring
  have hred : z ^ 3 = ((σ:ℂ)^2 - (s:ℂ)) * z - (σ:ℂ)*(s:ℂ) := by
    calc z ^ 3 = z * z ^ 2 := by ring
      _ = z * ((σ:ℂ) * z - (s:ℂ)) := by rw [hquad]
      _ = (σ:ℂ) * z^2 - (s:ℂ)*z := by ring
      _ = (σ:ℂ) * ((σ:ℂ) * z - (s:ℂ)) - (s:ℂ)*z := by rw [hquad]
      _ = ((σ:ℂ)^2 - (s:ℂ)) * z - (σ:ℂ)*(s:ℂ) := by ring
  have hAB : ((σ:ℂ)^2 - (s:ℂ) - 1) * z + (-(σ:ℂ)*(s:ℂ) - 1) = 0 := by
    linear_combination hz - hred
  have hABc : ((σ:ℂ)^2 - (s:ℂ) - 1) * (starRingEnd ℂ) z + (-(σ:ℂ)*(s:ℂ) - 1) = 0 := by
    have h := congrArg (starRingEnd ℂ) hAB
    simpa [map_add, map_mul, map_sub, map_neg, map_pow, map_one, map_ofNat,
      Complex.conj_ofReal] using h
  have hne : z - (starRingEnd ℂ) z ≠ 0 := by
    rw [sub_ne_zero]; intro h; exact him (Complex.conj_eq_iff_im.mp h.symm)
  have hA : (σ:ℂ)^2 - (s:ℂ) - 1 = 0 := by
    have hfac : ((σ:ℂ)^2 - (s:ℂ) - 1) * (z - (starRingEnd ℂ) z) = 0 := by
      linear_combination hAB - hABc
    rcases mul_eq_zero.mp hfac with h | h
    · exact h
    · exact absurd h hne
  have hB : -(σ:ℂ)*(s:ℂ) - 1 = 0 := by linear_combination hAB - z * hA
  have hEqA : σ^2 - s - 1 = 0 := by exact_mod_cast hA
  have hEqB : -σ*s - 1 = 0 := by exact_mod_cast hB
  have hcubic : s^3 + s^2 - 1 = 0 := by linear_combination (-σ*s + 1) * hEqB - s^2 * hEqA
  have hs2lt : s^2 < 1 := by nlinarith [hcubic, pow_pos hspos 3]
  have hs1 : s < 1 := by nlinarith [hs2lt, hspos]
  have hnorm : ‖z‖ ^ 2 = s := by rw [hs]; exact (Complex.normSq_eq_norm_sq z).symm
  nlinarith [norm_nonneg z, hs1, hnorm, sq_nonneg (‖z‖ - 1)]

end

end PDT

/-! ### Axiom audit -/

#print axioms PDT.cubic_conj_norm_lt_one
