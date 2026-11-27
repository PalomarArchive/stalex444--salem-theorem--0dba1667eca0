module
public import Mathlib
public import SalemPisot
public import SalemReciprocal
public import SalemRate

@[expose] public section
/-
Solution: proofs of the challenge statements.

(1)–(3) are transferred, unchanged from version 1, from the bridge module
SalemPisot — the Pisot-number form, and the assemblies of PdtSalemEndgame
(the main construction) and PdtSalemQuadUnit (the reciprocal quadratic
case) re-run there with the index and the family root kept. The inline
Salem block is definitionally PDT.SalemEndgame.IsSalem; the inline product
is definitionally PDT.SalemCircle.P.

(4) is transferred from SalemReciprocal; the inline reciprocity clause
`P.reverse = P ∨ P.reverse = -P` is definitionally SalemRate.IsReciprocal.
(5) is SalemRate.salem_rate. (6) is proved from (5): its rate is the
rate law of (5) at `P = X³ − X − 1`, `c = −1` (SalemRate.mu_rate calls
`salem_rate`), scaled by `ρ²`; the error ratio is the quotient of two shifts of
that limit. The two definitions of the challenge are repeated here with
identical bodies, and `lambdaE (k + 10)` is bridged to the ladder root
PDT.SalemFamily.mu ρ k (both are the largest root of the same polynomial in
`(1, ρ)`). Uniqueness of the root `> 1` is the minus-family trichotomy of
PdtSalemMinus (SalemRate.chi_root_unique); the Salem property comes from the
minus-family certificate of PdtSalemEndgame at the plastic pattern data of
PdtSalemPlasticPattern (SalemRate.mu_isSalem).
-/

namespace SalemTheorem

open Polynomial

/-- **Salem's theorem** for Pisot numbers: transported through the
pattern data of `minpoly ℤ α`. -/
theorem salem_theorem
    (alpha : ℝ) (halpha : 1 < alpha) (hint : IsIntegral ℤ alpha)
    (hpisot : ∀ z ∈ (minpoly ℚ alpha).aroots ℂ, z ≠ (alpha : ℂ) → ‖z‖ < 1)
    (eps : ℝ) (heps : 0 < eps) :
    (∃ tau : ℝ,
      (1 < tau ∧ IsIntegral ℤ tau ∧
        (∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 →
          z ≠ (tau : ℂ) → ‖z‖ ≤ 1) ∧
        (∃ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 ∧ ‖z‖ = 1) ∧
        (Polynomial.aeval ((tau : ℂ))⁻¹) (minpoly ℚ tau) = 0) ∧
      alpha - eps < tau ∧ tau < alpha) ∧
    (∃ tau : ℝ,
      (1 < tau ∧ IsIntegral ℤ tau ∧
        (∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 →
          z ≠ (tau : ℂ) → ‖z‖ ≤ 1) ∧
        (∃ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 ∧ ‖z‖ = 1) ∧
        (Polynomial.aeval ((tau : ℂ))⁻¹) (minpoly ℚ tau) = 0) ∧
      alpha < tau ∧ tau < alpha + eps) :=
  PDT.SalemPisot.salem_theorem alpha halpha hint hpisot eps heps

/-- **The main construction, with its family root.** -/
theorem salem_construction_two_sided
    (P : Polynomial ℤ) (hmonic : P.Monic)
    (alpha : ℝ) (halpha : 1 < alpha)
    (inside : Multiset ℂ) (hin : ∀ z ∈ inside, ‖z‖ < 1)
    (hconj : inside.map (starRingEnd ℂ) = inside)
    (hfac : P.map (Int.castRingHom ℂ)
      = (X - C (alpha : ℂ)) * (inside.map fun z => X - C z).prod)
    (hnd : (P.map (Int.castRingHom ℝ)).eval alpha⁻¹ ≠ 0)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      0 < (e : ℝ) * (P.map (Int.castRingHom ℝ)).eval alpha⁻¹ ∧
      (∃ m : ℕ, 2 ≤ m ∧ ∃ tau : ℝ,
        (1 < tau ∧ IsIntegral ℤ tau ∧
          (∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 →
            z ≠ (tau : ℂ) → ‖z‖ ≤ 1) ∧
          (∃ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 ∧ ‖z‖ = 1) ∧
          (Polynomial.aeval ((tau : ℂ))⁻¹) (minpoly ℚ tau) = 0) ∧
        ((X ^ m * P + C e * P.reverse).map (Int.castRingHom ℝ)).eval tau = 0 ∧
        alpha - eps < tau ∧ tau < alpha) ∧
      (∃ m : ℕ, 2 ≤ m ∧ ∃ tau : ℝ,
        (1 < tau ∧ IsIntegral ℤ tau ∧
          (∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 →
            z ≠ (tau : ℂ) → ‖z‖ ≤ 1) ∧
          (∃ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 ∧ ‖z‖ = 1) ∧
          (Polynomial.aeval ((tau : ℂ))⁻¹) (minpoly ℚ tau) = 0) ∧
        ((X ^ m * P - C e * P.reverse).map (Int.castRingHom ℝ)).eval tau = 0 ∧
        alpha < tau ∧ tau < alpha + eps) :=
  PDT.SalemPisot.salem_construction_two_sided P hmonic alpha halpha inside hin hconj
    hfac hnd eps heps

/-- **The reciprocal quadratic case, with its family root.** -/
theorem salem_quadratic_unit
    (r : ℤ) (hr : 3 ≤ r)
    (alpha : ℝ) (halpha : 1 < alpha)
    (hmin : alpha ^ 2 = (r : ℝ) * alpha - 1)
    (eps : ℝ) (heps : 0 < eps) :
    (∃ m : ℕ, 1 ≤ m ∧ ∃ tau : ℝ,
      (1 < tau ∧ IsIntegral ℤ tau ∧
        (∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 →
          z ≠ (tau : ℂ) → ‖z‖ ≤ 1) ∧
        (∃ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 ∧ ‖z‖ = 1) ∧
        (Polynomial.aeval ((tau : ℂ))⁻¹) (minpoly ℚ tau) = 0) ∧
      (((X ^ 2 - C r * X + 1) * (X ^ (2 * m) + 1) + X ^ (m + 1) : Polynomial ℤ).map
        (Int.castRingHom ℝ)).eval tau = 0 ∧
      alpha - eps < tau ∧ tau < alpha) ∧
    (∃ m : ℕ, 1 ≤ m ∧ ∃ tau : ℝ,
      (1 < tau ∧ IsIntegral ℤ tau ∧
        (∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 →
          z ≠ (tau : ℂ) → ‖z‖ ≤ 1) ∧
        (∃ z : ℂ, (Polynomial.aeval z) (minpoly ℚ tau) = 0 ∧ ‖z‖ = 1) ∧
        (Polynomial.aeval ((tau : ℂ))⁻¹) (minpoly ℚ tau) = 0) ∧
      (((X ^ 2 - C r * X + 1) * (X ^ (2 * m) + 1) - X ^ (m + 1) : Polynomial ℤ).map
        (Int.castRingHom ℝ)).eval tau = 0 ∧
      alpha < tau ∧ tau < alpha + eps) :=
  PDT.SalemPisot.salem_quadratic_unit r hr alpha halpha hmin eps heps

/-! ### Version 2 -/

/-- **(4)** with the degree-2 caveat. -/
theorem pisot_salem_dichotomy (P : Polynomial ℤ) (hmon : P.Monic)
    (hirr : Irreducible (P.map (algebraMap ℤ ℚ))) (hdeg : 3 ≤ P.natDegree)
    {lam : ℝ} (hlam : 1 < lam) (_hroot : Polynomial.aeval (lam : ℂ) P = 0)
    (hothers : ∀ z : ℂ, Polynomial.aeval z P = 0 → z ≠ (lam : ℂ) → ‖z‖ ≤ 1) :
    ((P.reverse = P ∨ P.reverse = -P) ↔ ∃ z : ℂ, Polynomial.aeval z P = 0 ∧ ‖z‖ = 1) ∧
    (¬ (P.reverse = P ∨ P.reverse = -P) ↔
      ∀ z : ℂ, Polynomial.aeval z P = 0 → z ≠ (lam : ℂ) → ‖z‖ < 1) ∧
    (((X ^ 2 - C 3 * X + 1 : Polynomial ℤ).reverse = X ^ 2 - C 3 * X + 1 ∨
        (X ^ 2 - C 3 * X + 1 : Polynomial ℤ).reverse = -(X ^ 2 - C 3 * X + 1)) ∧
      (1 < (3 + Real.sqrt 5) / 2 ∧
        ((3 + Real.sqrt 5) / 2) ^ 2 - 3 * ((3 + Real.sqrt 5) / 2) + 1 = 0 ∧
        ((3 + Real.sqrt 5) / 2)⁻¹ = (3 - Real.sqrt 5) / 2 ∧
        0 < (3 - Real.sqrt 5) / 2 ∧ (3 - Real.sqrt 5) / 2 < 1) ∧
      (∀ z : ℂ, z ^ 2 - 3 * z + 1 = 0 → ‖z‖ ≠ 1)) :=
  ⟨(SalemRate.pisot_salem_dichotomy P hmon hirr hdeg hlam _hroot hothers).1,
    (SalemRate.pisot_salem_dichotomy P hmon hirr hdeg hlam _hroot hothers).2,
    SalemRate.quadratic_caveat⟩

/-- **(5)** -/
theorem salem_rate
    (P : Polynomial ℤ) (hmonic : P.Monic)
    (alpha : ℝ) (halpha : 1 < alpha)
    (inside : Multiset ℂ) (hin : ∀ z ∈ inside, ‖z‖ < 1)
    (hconj : inside.map (starRingEnd ℂ) = inside)
    (hfac : P.map (Int.castRingHom ℂ)
      = (X - C (alpha : ℂ)) * (inside.map fun z => X - C z).prod)
    (hnd : (P.map (Int.castRingHom ℝ)).eval alpha⁻¹ ≠ 0) :
    0 < (P.derivative.map (Int.castRingHom ℝ)).eval alpha ∧
    (∀ (c : ℝ) (lam : ℕ → ℝ), Filter.Tendsto lam Filter.atTop (nhds alpha) →
      (∀ᶠ n in Filter.atTop, lam n ^ n * (P.map (Int.castRingHom ℝ)).eval (lam n)
        + c * (P.reverse.map (Int.castRingHom ℝ)).eval (lam n) = 0) →
      Filter.Tendsto (fun n : ℕ => (alpha - lam n) * alpha ^ n) Filter.atTop
        (nhds (c * (P.reverse.map (Int.castRingHom ℝ)).eval alpha
          / (P.derivative.map (Int.castRingHom ℝ)).eval alpha))) ∧
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      0 < (e : ℝ) * (P.map (Int.castRingHom ℝ)).eval alpha⁻¹ ∧
      0 < (e : ℝ) * (P.reverse.map (Int.castRingHom ℝ)).eval alpha ∧
      ∃ N : ℕ, 2 ≤ N ∧ ∃ lamB lamA : ℕ → ℝ,
        (∀ n : ℕ, N ≤ n →
          (1 < lamB n ∧ IsIntegral ℤ (lamB n) ∧
            (∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ (lamB n)) = 0 →
              z ≠ (lamB n : ℂ) → ‖z‖ ≤ 1) ∧
            (∃ z : ℂ, (Polynomial.aeval z) (minpoly ℚ (lamB n)) = 0 ∧ ‖z‖ = 1) ∧
            (Polynomial.aeval ((lamB n : ℂ))⁻¹) (minpoly ℚ (lamB n)) = 0) ∧
          ((X ^ n * P + C e * P.reverse).map (Int.castRingHom ℝ)).eval (lamB n) = 0 ∧
          lamB n < alpha ∧ lamB n < lamB (n + 1) ∧
          (1 < lamA n ∧ IsIntegral ℤ (lamA n) ∧
            (∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ (lamA n)) = 0 →
              z ≠ (lamA n : ℂ) → ‖z‖ ≤ 1) ∧
            (∃ z : ℂ, (Polynomial.aeval z) (minpoly ℚ (lamA n)) = 0 ∧ ‖z‖ = 1) ∧
            (Polynomial.aeval ((lamA n : ℂ))⁻¹) (minpoly ℚ (lamA n)) = 0) ∧
          ((X ^ n * P - C e * P.reverse).map (Int.castRingHom ℝ)).eval (lamA n) = 0 ∧
          alpha < lamA n ∧ lamA (n + 1) < lamA n) ∧
        Filter.Tendsto lamB Filter.atTop (nhds alpha) ∧
        Filter.Tendsto lamA Filter.atTop (nhds alpha) ∧
        Filter.Tendsto (fun n : ℕ => (alpha - lamB n) * alpha ^ n) Filter.atTop
          (nhds ((e : ℝ) * (P.reverse.map (Int.castRingHom ℝ)).eval alpha
            / (P.derivative.map (Int.castRingHom ℝ)).eval alpha)) ∧
        Filter.Tendsto (fun n : ℕ => (alpha - lamA n) * alpha ^ n) Filter.atTop
          (nhds (-((e : ℝ) * (P.reverse.map (Int.castRingHom ℝ)).eval alpha)
            / (P.derivative.map (Int.castRingHom ℝ)).eval alpha)) :=
  SalemRate.salem_rate P hmonic alpha halpha inside hin hconj hfac hnd

/-- The `E_m` polynomial `X^(m−2)·(X³ − X − 1) + (X³ + X² − 1)`, which is `(X − 1)` times the
Coxeter polynomial `E_m(X)` of the `E_m` diagram (Gross–Hironaka–McMullen 2009:
`E_n(x) = (x^(n−2)·Q(x) + R(x))/(x − 1)`, `Q = x³ − x − 1`, `R = x³ + x² − 1`), and is
Salem's construction `X^n·P − P.reverse` for `P = X³ − X − 1`, `n = m − 2`
(`P.reverse = −(X³ + X² − 1)`). -/
noncomputable def coxE (m : ℕ) : Polynomial ℤ :=
  X ^ (m - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1)

/-- `λ_m`: the largest real root `> 1` of `coxE m` (the supremum of the set of such roots).
Statement (6) proves that for `m ≥ 10` it is a root of `coxE m`, the only real root `> 1`,
lies in `(1, ρ)`, and is a Salem number. -/
noncomputable def lambdaE (m : ℕ) : ℝ :=
  sSup {x : ℝ | 1 < x ∧ Polynomial.aeval x (coxE m) = 0}

/-- `aeval x (coxE (k + 10))` is the library's `χ_{k+7}(x)`. -/
private theorem aeval_coxE (k : ℕ) (x : ℝ) :
    Polynomial.aeval x (coxE (k + 10)) = PDT.SalemFamily.chi (k + 7) x := by
  rw [coxE, PDT.SalemFamily.chi, PDT.SalemFamily.P, PDT.SalemFamily.Pstar,
    show k + 10 - 2 = k + 7 + 1 by omega]
  simp

/-- `lambdaE (k + 10)` is the library's E-ladder root `PDT.SalemFamily.mu ρ k`: both are the
largest root of `χ_{k+7}` among the reals `> 1`. -/
private theorem lambdaE_eq {rho : ℝ} (hrho : rho ^ 3 = rho + 1) (k : ℕ) :
    lambdaE (k + 10) = PDT.SalemFamily.mu rho k := by
  have hS : IsGreatest {x : ℝ | 1 < x ∧ Polynomial.aeval x (coxE (k + 10)) = 0}
      (PDT.SalemFamily.mu rho k) := by
    refine ⟨⟨PDT.SalemFamily.lam_gt_one hrho (by omega), ?_⟩, ?_⟩
    · rw [aeval_coxE]; exact PDT.SalemFamily.mu_root hrho k
    · rintro y ⟨_, hy⟩
      rw [aeval_coxE] at hy
      by_contra hlt
      push Not at hlt
      by_cases hyr : y < rho
      · exact PDT.SalemFamily.lam_max hrho (by omega) hlt hyr hy
      · exact (PDT.SalemFamily.chi_pos_of_rho_le hrho _ (not_lt.mp hyr)).ne' hy
  exact hS.csSup_eq

/-- The scaled gap `(ρ − λ_m)·ρ^m` along `m = k + 10`: the rate law of (5) at
`P = X³ − X − 1`, `c = −1`, times `ρ²`. -/
private theorem rate_shift {rho : ℝ} (hrho : rho ^ 3 = rho + 1) :
    Filter.Tendsto (fun m : ℕ => (rho - lambdaE m) * rho ^ m) Filter.atTop
      (nhds ((rho + 1) ^ 2 / (3 * rho ^ 2 - 1))) := by
  refine (Filter.tendsto_add_atTop_iff_nat 10).mp ?_
  have h := (SalemRate.mu_rate hrho).mul_const (rho ^ 2)
  have hval : (rho ^ 2 + rho) / (3 * rho ^ 2 - 1) * rho ^ 2
      = (rho + 1) ^ 2 / (3 * rho ^ 2 - 1) := by
    rw [div_mul_eq_mul_div]
    congr 1
    linear_combination (rho + 1) * hrho
  rw [hval] at h
  refine h.congr (fun k => ?_)
  rw [lambdaE_eq hrho k, show k + 10 = (k + 8) + 2 by omega, pow_add]
  ring

/-- **(6)** -/
theorem rate_law (rho : ℝ) (hrho : rho ^ 3 = rho + 1) :
    (∀ m : ℕ, 10 ≤ m →
      Polynomial.aeval (lambdaE m) (coxE m) = 0 ∧ lambdaE m < rho ∧
      (∀ y : ℝ, 1 < y → Polynomial.aeval y (coxE m) = 0 → y = lambdaE m) ∧
      (1 < lambdaE m ∧ IsIntegral ℤ (lambdaE m) ∧
        (∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ (lambdaE m)) = 0 →
          z ≠ (lambdaE m : ℂ) → ‖z‖ ≤ 1) ∧
        (∃ z : ℂ, (Polynomial.aeval z) (minpoly ℚ (lambdaE m)) = 0 ∧ ‖z‖ = 1) ∧
        (Polynomial.aeval ((lambdaE m : ℂ))⁻¹) (minpoly ℚ (lambdaE m)) = 0)) ∧
    Filter.Tendsto (fun m : ℕ => (rho - lambdaE m) * rho ^ m) Filter.atTop
      (nhds ((rho + 1) ^ 2 / (3 * rho ^ 2 - 1))) ∧
    Filter.Tendsto (fun m : ℕ => (rho - lambdaE (m + 1)) / (rho - lambdaE m)) Filter.atTop
      (nhds rho⁻¹) := by
  have hr1 : 1 < rho := PDT.SalemFamily.one_lt_of_cubic hrho
  have hrate := rate_shift hrho
  refine ⟨fun m hm => ?_, hrate, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [lambdaE_eq hrho k]
    refine ⟨?_, PDT.SalemFamily.mu_lt_rho hrho k, fun y hy1 hy => ?_,
      SalemRate.mu_isSalem hrho k⟩
    · rw [aeval_coxE]; exact PDT.SalemFamily.mu_root hrho k
    · rw [aeval_coxE] at hy
      exact SalemRate.chi_root_unique hrho k hy1 hy
  · -- the error ratio: `a_{m+1}/(ρ·a_m)` with `a_m = (ρ − λ_m)·ρ^m → C ≠ 0`
    have hC : (rho + 1) ^ 2 / (3 * rho ^ 2 - 1) ≠ 0 := by
      apply div_ne_zero <;> nlinarith
    have hnext := (Filter.tendsto_add_atTop_iff_nat 1).mpr hrate
    have h := hnext.div (hrate.const_mul rho) (mul_ne_zero (by linarith) hC)
    have hval : (rho + 1) ^ 2 / (3 * rho ^ 2 - 1) / (rho * ((rho + 1) ^ 2 / (3 * rho ^ 2 - 1)))
        = rho⁻¹ := by
      have hr0 : rho ≠ 0 := by linarith
      have key : ∀ D : ℝ, D ≠ 0 → D / (rho * D) = rho⁻¹ := fun D hD => by field_simp
      exact key _ hC
    rw [hval] at h
    refine h.congr (fun m => ?_)
    have hpow : rho ^ (m + 1) ≠ 0 := pow_ne_zero _ (by linarith)
    show (rho - lambdaE (m + 1)) * rho ^ (m + 1) / (rho * ((rho - lambdaE m) * rho ^ m)) = _
    rw [show rho * ((rho - lambdaE m) * rho ^ m) = (rho - lambdaE m) * rho ^ (m + 1) by ring]
    exact mul_div_mul_right _ _ hpow

end SalemTheorem

/-! ### Axiom audit — every build prints the audit for the compared theorems -/

#print axioms SalemTheorem.salem_theorem
#print axioms SalemTheorem.salem_construction_two_sided
#print axioms SalemTheorem.salem_quadratic_unit
#print axioms SalemTheorem.pisot_salem_dichotomy
#print axioms SalemTheorem.salem_rate
#print axioms SalemTheorem.rate_law
