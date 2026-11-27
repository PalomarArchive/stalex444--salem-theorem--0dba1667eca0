module
public import Mathlib

@[expose] public section
/-!
# SalemReciprocal — the reciprocal / Pisot dichotomy in degree `≥ 3`

Classical (Salem 1963, p. 26; Smyth 2015, Lemma 1; Hironaka 2006, §3.3; McKee–Smyth 2012,
Lemma 6.2); no novelty is claimed. `P ∈ ℤ[X]` is monic and irreducible over `ℚ`;
`IsReciprocal P` means `P.reverse = ±P`.

* `reciprocal_of_common_root` — if `P` and `P.reverse` share a complex root, `P` is
  reciprocal;
* `reciprocal_of_circle_root` — a root on the unit circle makes `P` reciprocal
  (`z̄ = 1/z` is a root);
* `circle_root_of_reciprocal` — if moreover `deg P ≥ 3`, `P` has a real root `λ > 1` and
  every other complex root has `‖z‖ ≤ 1`, then reciprocal ⇒ a root on the circle;
* `pisot_salem_dichotomy` — under those hypotheses: reciprocal ⟺ root on the circle, and
  non-reciprocal ⟺ every other root strictly inside;
* `quadratic_caveat` — `x² − 3x + 1` is reciprocal, has the root `(3 + √5)/2 > 1`, and no
  root on the circle: the degree hypothesis is needed (the whole family `x² − a·x + 1`,
  `a ≥ 3`, behaves this way; this is its smallest member).
-/

namespace SalemRate

open Complex Polynomial Filter Topology

/-- `P` is reciprocal: its reversal is `±P`. -/
def IsReciprocal (P : ℤ[X]) : Prop := P.reverse = P ∨ P.reverse = -P

/-- `z⁻¹` is a root of `P.reverse` iff `z` is a root of `P` (`z ≠ 0`). -/
lemma aeval_reverse_inv (P : ℤ[X]) {z : ℂ} (hz0 : z ≠ 0) :
    aeval z⁻¹ P.reverse = 0 ↔ aeval z P = 0 := by
  letI := invertibleOfNonzero hz0
  have h := eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) z P
  rw [invOf_eq_inv] at h
  simpa [aeval_def] using h

/-- **Common root ⇒ reciprocal.** If a monic, `ℚ`-irreducible `P ∈ ℤ[X]` shares a complex
root with its reversal, then `P.reverse = ±P`. -/
theorem reciprocal_of_common_root (P : ℤ[X]) (hmon : P.Monic)
    (hirr : Irreducible (P.map (algebraMap ℤ ℚ))) {z : ℂ}
    (hz : aeval z P = 0) (hzr : aeval z P.reverse = 0) : IsReciprocal P := by
  set Pq := P.map (algebraMap ℤ ℚ) with hPq
  have hmq : Pq.Monic := hmon.map _
  have hzq : aeval z Pq = 0 := by rw [hPq, aeval_map_algebraMap]; exact hz
  have hmin : Pq = minpoly ℚ z := minpoly.eq_of_irreducible_of_monic hirr hzq hmq
  set R := P.reverse.map (algebraMap ℤ ℚ) with hR
  have hdvd : Pq ∣ R := by
    rw [hmin]; apply minpoly.dvd; rw [hR, aeval_map_algebraMap]; exact hzr
  obtain ⟨g, hg⟩ := hdvd
  have hR0coeff : R.coeff 0 = 1 := by
    rw [hR, coeff_map, coeff_zero_reverse, hmon.leadingCoeff]
    exact map_one _
  have hR0 : R ≠ 0 := by
    intro h; rw [h, coeff_zero] at hR0coeff; exact zero_ne_one hR0coeff
  have hPq0 : Pq ≠ 0 := hmq.ne_zero
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hR0 hg
  have hdegR : R.natDegree ≤ P.natDegree :=
    (natDegree_map_le).trans (reverse_natDegree_le P)
  have hdegPq : Pq.natDegree = P.natDegree := hmon.natDegree_map _
  have hdegg : g.natDegree = 0 := by
    have := natDegree_mul hPq0 hg0
    rw [← hg] at this
    omega
  set c := g.coeff 0 with hc
  have hgC : g = C c := eq_C_of_natDegree_eq_zero hdegg
  have hcoef : ∀ k, ((P.reverse.coeff k : ℤ) : ℚ) = (P.coeff k : ℚ) * c := by
    intro k
    have := congrArg (fun f => f.coeff k) hg
    rw [hR, coeff_map, hgC, coeff_mul_C, hPq, coeff_map] at this
    simpa using this
  -- k = 0 : 1 = P.coeff 0 * c
  have h0 := hcoef 0
  rw [coeff_zero_reverse, hmon.leadingCoeff] at h0
  -- k = d : P.coeff 0 = c
  have hd := hcoef P.natDegree
  rw [coeff_reverse, revAt_le (le_refl _), Nat.sub_self, hmon.coeff_natDegree] at hd
  rw [Int.cast_one, one_mul] at hd
  have hsq : P.coeff 0 * P.coeff 0 = 1 := by
    have : ((P.coeff 0 * P.coeff 0 : ℤ) : ℚ) = 1 := by
      push_cast; linear_combination (P.coeff 0 : ℚ) * hd - h0
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hsq with ha | ha
  · left
    have hc1 : c = 1 := by rw [← hd, ha]; simp
    ext k
    have := hcoef k
    rw [hc1, mul_one] at this
    exact_mod_cast this
  · right
    have hc1 : c = -1 := by rw [← hd, ha]; simp
    ext k
    have := hcoef k
    rw [hc1, mul_neg_one] at this
    rw [coeff_neg]
    exact_mod_cast this

/-- **A root on the circle ⇒ reciprocal.** If a monic, `ℚ`-irreducible `P ∈ ℤ[X]` has a
complex root `z` with `‖z‖ = 1`, then `P.reverse = ±P` (since `z̄ = 1/z` is also a root). -/
theorem reciprocal_of_circle_root (P : ℤ[X]) (hmon : P.Monic)
    (hirr : Irreducible (P.map (algebraMap ℤ ℚ))) {z : ℂ}
    (hz : aeval z P = 0) (hz1 : ‖z‖ = 1) : IsReciprocal P := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
  have hconj : aeval ((starRingEnd ℂ) z) P = 0 := by
    have e : ∀ u : ℂ, aeval u P = aeval u (P.map (algebraMap ℤ ℝ)) := fun u =>
      (aeval_map_algebraMap ℝ u P).symm
    rw [e, aeval_conj, ← e, hz, map_zero]
  have hinv : aeval z⁻¹ P = 0 := by rw [Complex.inv_eq_conj hz1]; exact hconj
  have hzr : aeval z P.reverse = 0 := by
    have h := (aeval_reverse_inv P (inv_ne_zero hz0)).mpr hinv
    rwa [inv_inv] at h
  exact reciprocal_of_common_root P hmon hirr hz hzr

/-- **Reciprocal + Pisot-type root pattern in degree `≥ 3` ⇒ a root on the circle.** -/
theorem circle_root_of_reciprocal (P : ℤ[X]) (hmon : P.Monic)
    (hirr : Irreducible (P.map (algebraMap ℤ ℚ))) (hdeg : 3 ≤ P.natDegree)
    {lam : ℝ} (hlam : 1 < lam)
    (hothers : ∀ z : ℂ, aeval z P = 0 → z ≠ (lam : ℂ) → ‖z‖ ≤ 1)
    (hrec : IsReciprocal P) : ∃ z : ℂ, aeval z P = 0 ∧ ‖z‖ = 1 := by
  by_contra hno
  push Not at hno
  -- the constant coefficient is `±1`, so roots are nonzero
  have hc0 : P.coeff 0 ≠ 0 := by
    have h1 : P.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse, hmon.leadingCoeff]
    rcases hrec with h | h
    · rw [h] at h1; rw [h1]; exact one_ne_zero
    · rw [h, coeff_neg] at h1; intro h0; rw [h0] at h1; simp at h1
  have hnz : ∀ z : ℂ, aeval z P = 0 → z ≠ 0 := by
    intro z hz h0
    rw [h0, aeval_def, eval₂_at_zero] at hz
    exact hc0 ((RingHom.injective_int (algebraMap ℤ ℂ)) (by rw [hz, map_zero]))
  -- roots are closed under inversion
  have hinvroot : ∀ z : ℂ, aeval z P = 0 → aeval z⁻¹ P = 0 := by
    intro z hz
    have h := (aeval_reverse_inv P (hnz z hz)).mpr hz
    rcases hrec with e | e
    · rwa [e] at h
    · rw [e, map_neg, neg_eq_zero] at h; exact h
  have hlamC : ‖(lam : ℂ)‖ = lam := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  -- every root is `λ` or `λ⁻¹`
  have hcases : ∀ z : ℂ, aeval z P = 0 → z = (lam : ℂ) ∨ z = (lam : ℂ)⁻¹ := by
    intro z hz
    by_cases hzl : z = (lam : ℂ)
    · exact Or.inl hzl
    · right
      have hlt : ‖z‖ < 1 := lt_of_le_of_ne (hothers z hz hzl) (hno z hz)
      have hz0 := hnz z hz
      have hgt : 1 < ‖z⁻¹‖ := by
        rw [norm_inv]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hz0, hlt⟩
      have hzi : z⁻¹ = (lam : ℂ) := by
        by_contra hne
        have := hothers z⁻¹ (hinvroot z hz) hne
        linarith
      rw [← hzi, inv_inv]
  -- count distinct roots
  set PC := P.map (algebraMap ℤ ℂ) with hPC
  have hPC0 : PC ≠ 0 := (hmon.map _).ne_zero
  have hcard : PC.roots.card = P.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hPC, hmon.natDegree_map]
  have hsep : PC.Separable := by
    have hs : (P.map (algebraMap ℤ ℚ)).Separable := hirr.separable
    have := hs.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  have hnd := nodup_roots hsep
  classical
  have hsub : PC.roots.toFinset ⊆ {(lam : ℂ), (lam : ℂ)⁻¹} := by
    intro z hz
    rw [Multiset.mem_toFinset, hPC, mem_roots_map_of_injective
      (RingHom.injective_int (algebraMap ℤ ℂ)) hmon.ne_zero] at hz
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact hcases z (by rw [aeval_def]; exact hz)
  have h2 : PC.roots.toFinset.card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  rw [Multiset.toFinset_card_of_nodup hnd, hcard] at h2
  omega

/-- **The dichotomy in degree `≥ 3`.** Let `P ∈ ℤ[X]` be monic, irreducible over `ℚ`,
of degree `≥ 3`, with a real root `λ > 1` and every other complex root in `‖z‖ ≤ 1`. Then
`P` is reciprocal iff it has a root on the unit circle; equivalently, `P` is
non-reciprocal iff every other root lies strictly inside the circle. -/
theorem pisot_salem_dichotomy (P : ℤ[X]) (hmon : P.Monic)
    (hirr : Irreducible (P.map (algebraMap ℤ ℚ))) (hdeg : 3 ≤ P.natDegree)
    {lam : ℝ} (hlam : 1 < lam) (_hroot : aeval (lam : ℂ) P = 0)
    (hothers : ∀ z : ℂ, aeval z P = 0 → z ≠ (lam : ℂ) → ‖z‖ ≤ 1) :
    (IsReciprocal P ↔ ∃ z : ℂ, aeval z P = 0 ∧ ‖z‖ = 1) ∧
      (¬ IsReciprocal P ↔ ∀ z : ℂ, aeval z P = 0 → z ≠ (lam : ℂ) → ‖z‖ < 1) := by
  -- (`_hroot` is part of the stated root pattern; the argument does not consume it.)
  have hlamC : ‖(lam : ℂ)‖ = lam := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hmain : IsReciprocal P ↔ ∃ z : ℂ, aeval z P = 0 ∧ ‖z‖ = 1 :=
    ⟨circle_root_of_reciprocal P hmon hirr hdeg hlam hothers,
      fun ⟨z, hz, hz1⟩ => reciprocal_of_circle_root P hmon hirr hz hz1⟩
  refine ⟨hmain, ?_⟩
  rw [hmain]
  constructor
  · intro hno z hz hzl
    refine lt_of_le_of_ne (hothers z hz hzl) ?_
    intro h1; exact hno ⟨z, hz, h1⟩
  · rintro hin ⟨z, hz, hz1⟩
    by_cases hzl : z = (lam : ℂ)
    · rw [hzl, hlamC] at hz1; linarith
    · have := hin z hz hzl; linarith

/-! ### The degree-2 caveat: `x² − 3x + 1` -/

/-- **The degree hypothesis is needed.** `x² − 3x + 1` is reciprocal, has the real root
`(3 + √5)/2 > 1` whose conjugate is its inverse, and has no root on the unit circle. -/
theorem quadratic_caveat :
    IsReciprocal (X ^ 2 - C 3 * X + 1 : ℤ[X]) ∧
      (1 < (3 + Real.sqrt 5) / 2 ∧
        ((3 + Real.sqrt 5) / 2) ^ 2 - 3 * ((3 + Real.sqrt 5) / 2) + 1 = 0 ∧
        ((3 + Real.sqrt 5) / 2)⁻¹ = (3 - Real.sqrt 5) / 2 ∧
        0 < (3 - Real.sqrt 5) / 2 ∧ (3 - Real.sqrt 5) / 2 < 1) ∧
      (∀ z : ℂ, z ^ 2 - 3 * z + 1 = 0 → ‖z‖ ≠ 1) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5lt : Real.sqrt 5 < 3 := by nlinarith
  have h5gt : 1 < Real.sqrt 5 := by nlinarith
  refine ⟨?_, ⟨by linarith, by linear_combination (1 / 4 : ℝ) * h5, ?_, by linarith,
    by linarith⟩, ?_⟩
  · left
    have hdeg : (X ^ 2 - C 3 * X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    ext k
    rw [coeff_reverse, hdeg]
    by_cases hk : k ≤ 2
    · rw [revAt_le hk]
      interval_cases k <;> simp [coeff_X, coeff_one]
    · rw [revAt_eq_self_of_lt (by omega)]
  · rw [inv_div, div_eq_div_iff (by linarith) (by norm_num)]
    linear_combination h5
  · intro z hz hz1
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
    have hinv : z⁻¹ = (starRingEnd ℂ) z := Complex.inv_eq_conj hz1
    have hsum : z + z⁻¹ = 3 := by
      field_simp
      linear_combination hz
    rw [hinv, Complex.add_conj] at hsum
    have hre : z.re = 3 / 2 := by
      have := congrArg Complex.re hsum
      simp at this
      linarith
    have := Complex.abs_re_le_norm z
    rw [hre, hz1] at this
    norm_num [abs_of_pos] at this

end SalemRate

/-! ### Axiom audit -/

#print axioms SalemRate.pisot_salem_dichotomy
#print axioms SalemRate.quadratic_caveat
