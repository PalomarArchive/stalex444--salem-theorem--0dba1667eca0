module
public import Mathlib
public import SalemPisot
public import PdtSalemPlasticPattern

@[expose] public section
/-!
# SalemRate — Salem's construction with its rate of approach

## The root-perturbation theorem

`rate_core` / `rate_of_roots`: let `P, Q ∈ ℝ[X]`, `α > 1` a simple root of `P`, and
`λ : ℕ → ℝ` a sequence with `λ_n → α` and, eventually, `λ_nⁿ·P(λ_n) + Q(λ_n) = 0`. Then
`(α − λ_n)·αⁿ → Q(α)/P′(α)`.

Proof. Write `P = (X − α)·G` with `G(α) = P′(α) ≠ 0` (the factorization used by
Hironaka 2006, proof of Thm 13, p. 507, there for `Q = −P*`). The root equation reads
`(α − λ_n)·λ_nⁿ·G(λ_n) = Q(λ_n)`. Fix `a = (1 + α)/2`. Eventually `λ_n > a`, so
`|α − λ_n| ≤ K·a⁻ⁿ`, hence `n·(α − λ_n) → 0`, hence `n·log(α/λ_n) → 0` (from
`|log(α/λ)| ≤ |α − λ|` for `λ ≥ 1`), hence `(α/λ_n)ⁿ → 1`; and
`(α − λ_n)·αⁿ = (α/λ_n)ⁿ·Q(λ_n)/G(λ_n) → Q(α)/G(α)`. The a-priori bound is what lets
`λ_nⁿ` be replaced by `αⁿ`; convergence `λ_n → α` alone would not.

## The general rate along Salem's construction

`salem_rate`: for a monic integer polynomial `P` with the Pisot pattern (one real root
`α > 1`, the other complex roots strictly inside the unit circle) and `P(1/α) ≠ 0` —
the hypotheses of version 1's `salem_construction_two_sided` — with `e = ±1` the sign
of `P(1/α)`, there are, for all `n ≥ N`, Salem roots `λ⁻_n < α` of `XⁿP + e·P*` and
`λ⁺_n > α` of `XⁿP − e·P*` (`P* = P.reverse`), monotone and converging to `α`, with

  `(α − λ⁻_n)·αⁿ → e·P*(α)/P′(α) > 0`,  `(α − λ⁺_n)·αⁿ → −e·P*(α)/P′(α) < 0`;

and for every real `c`, every sequence of roots of `XⁿP + c·P*` converging to `α`
satisfies `(α − λ_n)·αⁿ → c·P*(α)/P′(α)`: the coefficient carries the construction's
own sign `c` (not `−c`), and the limit has the sign of `c·P(1/α)`. For `c = −1`
(`tⁿP − P*`) this is the modulus form of Hironaka's identity, exact as she prints
it; for `c = +1` her right side takes a factor `−1`.

## The `E_m` instance

`cubic_reverse`, `chi_root_unique`, `mu_isSalem`, `mu_rate`: for `P = X³ − X − 1`
(`P* = −(X³ + X² − 1)`) the ladder `μ_k` of `PdtSalemFamily` (the largest root of
`X^(k+8)·P − P*`, the `E_m` polynomial times `X − 1` at `m = k + 10`) is the only real
root `> 1`, is a Salem number, and `(ρ − μ_k)·ρ^(k+8) → (ρ² + ρ)/(3ρ² − 1)`, read off
from `salem_rate` (its rate-law conjunct) with `c = −1`.
-/

namespace SalemRate

open Polynomial Filter Topology

noncomputable section

/-! ### The root-perturbation theorem -/

/-- **The root-perturbation theorem, factored form.** If `P = (X − C α)·G` with `α > 1`
and `G(α) ≠ 0`, and `λ_n → α` with `λ_nⁿ·P(λ_n) + Q(λ_n) = 0` eventually, then
`(α − λ_n)·αⁿ → Q(α)/G(α)`. -/
theorem rate_core (P G Q : ℝ[X]) {alpha : ℝ} (halpha : 1 < alpha)
    (hfac : P = (X - C alpha) * G) (hG : G.eval alpha ≠ 0)
    {lam : ℕ → ℝ} (hlim : Tendsto lam atTop (𝓝 alpha))
    (hroot : ∀ᶠ n in atTop, lam n ^ n * P.eval (lam n) + Q.eval (lam n) = 0) :
    Tendsto (fun n : ℕ => (alpha - lam n) * alpha ^ n) atTop
      (𝓝 (Q.eval alpha / G.eval alpha)) := by
  set a : ℝ := (1 + alpha) / 2 with ha
  have ha1 : 1 < a := by rw [ha]; linarith
  have haα : a < alpha := by rw [ha]; linarith
  have hGt : Tendsto (fun n => G.eval (lam n)) atTop (𝓝 (G.eval alpha)) :=
    (G.continuous.tendsto alpha).comp hlim
  have hQt : Tendsto (fun n => Q.eval (lam n)) atTop (𝓝 (Q.eval alpha)) :=
    (Q.continuous.tendsto alpha).comp hlim
  have hGabs : 0 < |G.eval alpha| := abs_pos.mpr hG
  have ev1 : ∀ᶠ n in atTop, a < lam n := hlim.eventually (lt_mem_nhds haα)
  have ev2 : ∀ᶠ n in atTop, |G.eval alpha| / 2 < |G.eval (lam n)| :=
    hGt.abs.eventually (lt_mem_nhds (by linarith))
  have ev3 : ∀ᶠ n in atTop, |Q.eval (lam n)| < |Q.eval alpha| + 1 :=
    hQt.abs.eventually (gt_mem_nhds (by linarith))
  -- the identity `(α − λ)·λⁿ·G(λ) = Q(λ)`
  have hid : ∀ᶠ n in atTop, (alpha - lam n) * lam n ^ n * G.eval (lam n) = Q.eval (lam n) := by
    filter_upwards [hroot] with n hn
    rw [hfac, eval_mul, eval_sub, eval_X, eval_C] at hn
    linear_combination -hn
  set K : ℝ := (|Q.eval alpha| + 1) / (|G.eval alpha| / 2) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set r : ℝ := a⁻¹ with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr]; exact inv_lt_one_of_one_lt₀ ha1
  -- the a-priori bound `|α − λ| ≤ K·a⁻ⁿ`
  have hbound : ∀ᶠ n in atTop, |alpha - lam n| ≤ K * r ^ n := by
    filter_upwards [ev1, ev2, ev3, hid] with n h1 h2 h3 h4
    have hl0 : 0 < lam n := by linarith
    have hapow : a ^ n ≤ lam n ^ n := pow_le_pow_left₀ (by linarith) h1.le n
    have hapos : 0 < a ^ n := pow_pos (by linarith) n
    have habs : |alpha - lam n| * lam n ^ n * |G.eval (lam n)| = |Q.eval (lam n)| := by
      rw [← h4, abs_mul, abs_mul, abs_of_pos (pow_pos hl0 n)]
    have hstep : |alpha - lam n| * a ^ n * (|G.eval alpha| / 2)
        ≤ |Q.eval alpha| + 1 := by
      have e1 : |alpha - lam n| * a ^ n * (|G.eval alpha| / 2)
          ≤ |alpha - lam n| * lam n ^ n * |G.eval (lam n)| := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hapow (abs_nonneg _)) h2.le
          (by positivity) (by positivity)
      linarith
    have hrn : r ^ n = (a ^ n)⁻¹ := by rw [hr, inv_pow]
    have hKa : |alpha - lam n| * a ^ n ≤ K := by
      rw [hK, le_div_iff₀ (by positivity)]; linarith [hstep]
    calc |alpha - lam n| = |alpha - lam n| * a ^ n * r ^ n := by
          rw [hrn, mul_assoc, mul_inv_cancel₀ hapos.ne', mul_one]
      _ ≤ K * r ^ n := mul_le_mul_of_nonneg_right hKa (by positivity)
  -- `n·|α − λ_n| → 0`
  have hn0 : Tendsto (fun n : ℕ => (n : ℝ) * |alpha - lam n|) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ => K * ((n : ℝ) * r ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · exact Eventually.of_forall fun n => by positivity
    · filter_upwards [hbound] with n hn
      have : (n : ℝ) * |alpha - lam n| ≤ (n : ℝ) * (K * r ^ n) :=
        mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)
      linarith [this]
  -- `n·log(α/λ_n) → 0`
  have hlog : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (alpha / lam n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn0 ?_ ?_
    · exact Eventually.of_forall fun n => abs_nonneg _
    · filter_upwards [ev1] with n h1
      have hl0 : 0 < lam n := by linarith
      have hl1 : 1 ≤ lam n := by linarith
      have hq : 0 < alpha / lam n := div_pos (by linarith) hl0
      have hup : Real.log (alpha / lam n) ≤ |alpha - lam n| := by
        have h := Real.log_le_sub_one_of_pos hq
        have : alpha / lam n - 1 = (alpha - lam n) / lam n := by field_simp
        rw [this] at h
        refine h.trans ?_
        rw [div_le_iff₀ hl0]
        calc alpha - lam n ≤ |alpha - lam n| := le_abs_self _
          _ ≤ |alpha - lam n| * lam n := le_mul_of_one_le_right (abs_nonneg _) hl1
      have hlo : -|alpha - lam n| ≤ Real.log (alpha / lam n) := by
        have h := Real.one_sub_inv_le_log_of_pos hq
        have : 1 - (alpha / lam n)⁻¹ = (alpha - lam n) / alpha := by
          field_simp
        rw [this] at h
        refine le_trans ?_ h
        rw [le_div_iff₀ (by linarith)]
        have : -|alpha - lam n| ≤ alpha - lam n := neg_abs_le _
        nlinarith [abs_nonneg (alpha - lam n)]
      show |(n : ℝ) * Real.log (alpha / lam n)| ≤ (n : ℝ) * |alpha - lam n|
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hlo, hup⟩) (Nat.cast_nonneg n)
  -- `(α/λ_n)ⁿ → 1`
  have hpow : Tendsto (fun n : ℕ => (alpha / lam n) ^ n) atTop (𝓝 1) := by
    have hexp : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * Real.log (alpha / lam n)))
        atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto 0).comp hlog
      rwa [Real.exp_zero] at this
    refine hexp.congr' ?_
    filter_upwards [ev1] with n h1
    have hq : 0 < alpha / lam n := div_pos (by linarith) (by linarith)
    rw [Real.exp_nat_mul, Real.exp_log hq]
  -- assemble
  have hlimit := hpow.mul (hQt.div hGt hG)
  rw [one_mul] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [ev1, ev2, hid] with n h1 h2 h4
  have hl0 : lam n ≠ 0 := by linarith
  have hGn : G.eval (lam n) ≠ 0 := by
    intro h; rw [h, abs_zero] at h2; linarith
  show (alpha / lam n) ^ n * (Q.eval (lam n) / G.eval (lam n)) = (alpha - lam n) * alpha ^ n
  rw [← h4, div_pow]
  field_simp

/-- **The root-perturbation theorem.** If `α > 1` is a simple root of `P ∈ ℝ[X]`, and
`λ_n → α` with `λ_nⁿ·P(λ_n) + Q(λ_n) = 0` eventually, then
`(α − λ_n)·αⁿ → Q(α)/P′(α)`. -/
theorem rate_of_roots (P Q : ℝ[X]) {alpha : ℝ} (halpha : 1 < alpha)
    (hP : P.eval alpha = 0) (hd : P.derivative.eval alpha ≠ 0)
    {lam : ℕ → ℝ} (hlim : Tendsto lam atTop (𝓝 alpha))
    (hroot : ∀ᶠ n in atTop, lam n ^ n * P.eval (lam n) + Q.eval (lam n) = 0) :
    Tendsto (fun n : ℕ => (alpha - lam n) * alpha ^ n) atTop
      (𝓝 (Q.eval alpha / P.derivative.eval alpha)) := by
  set G := P /ₘ (X - C alpha) with hGdef
  have hfac : P = (X - C alpha) * G := (mul_divByMonic_eq_iff_isRoot.mpr hP).symm
  have hder : P.derivative.eval alpha = G.eval alpha := by
    conv_lhs => rw [hfac]
    simp [derivative_mul]
  rw [hder] at hd ⊢
  exact rate_core P G Q halpha hfac hd hlim hroot

/-! ### The two ladders, as sequences -/

/-- The below-ladder of `PdtPisotLadder` and the above-ladder of `PdtSalemEndgame`, with the
finiteness discharge, as sequences: for all `n ≥ N` both rungs are Salem numbers, roots of
`XⁿP + Q` (below) and `XⁿP − Q` (above), monotone, converging to `α`, and each carries
its rate. -/
theorem two_ladders (alpha : ℝ) (halpha : 1 < alpha) (Pr G Qc : ℝ[X])
    (hfacR : Pr = (X - C alpha) * G) (hG : ∀ x : ℝ, 1 ≤ x → 0 < G.eval x)
    (hQca : 0 < Qc.eval alpha)
    (certB : ∀ m : ℕ, 2 ≤ m → ∀ tau : ℝ, 1 < tau → (X ^ m * Pr + Qc).eval tau = 0 →
      (∀ n : ℤ, tau ≠ (n : ℝ)) → (∀ n : ℤ, tau + tau⁻¹ ≠ (n : ℝ)) →
      PDT.SalemEndgame.IsSalem tau)
    (certA : ∀ m : ℕ, 2 ≤ m → ∀ tau : ℝ, 1 < tau → (X ^ m * Pr + -Qc).eval tau = 0 →
      (∀ n : ℤ, tau ≠ (n : ℝ)) → (∀ n : ℤ, tau + tau⁻¹ ≠ (n : ℝ)) →
      PDT.SalemEndgame.IsSalem tau) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ lamB lamA : ℕ → ℝ,
      (∀ n : ℕ, N ≤ n →
        PDT.SalemEndgame.IsSalem (lamB n) ∧ (X ^ n * Pr + Qc).eval (lamB n) = 0 ∧
        lamB n < alpha ∧ lamB n < lamB (n + 1) ∧
        PDT.SalemEndgame.IsSalem (lamA n) ∧ (X ^ n * Pr + -Qc).eval (lamA n) = 0 ∧
        alpha < lamA n ∧ lamA (n + 1) < lamA n) ∧
      Tendsto lamB atTop (𝓝 alpha) ∧ Tendsto lamA atTop (𝓝 alpha) ∧
      Tendsto (fun n : ℕ => (alpha - lamB n) * alpha ^ n) atTop
        (𝓝 (Qc.eval alpha / G.eval alpha)) ∧
      Tendsto (fun n : ℕ => (alpha - lamA n) * alpha ^ n) atTop
        (𝓝 ((-Qc).eval alpha / G.eval alpha)) := by
  have hGa : G.eval alpha ≠ 0 := (hG alpha halpha.le).ne'
  -- below
  obtain ⟨c, hc1, hca, hwin⟩ := PDT.SalemEndgame.window_below Qc halpha hQca
  obtain ⟨M, lam, hprops, htend⟩ :=
    PDT.PisotLadder.pisot_ladder_family Pr G Qc alpha c halpha hc1 hca hfacR hG hwin
  have hinj : Set.InjOn lam (Set.Ici M) :=
    PDT.SalemEndgame.injOn_of_strict_mono_step lam M fun m hm => (hprops m hm).2.2.2
  obtain ⟨M', hMM', hnd⟩ := PDT.SalemEndgame.eventually_nondegenerate lam M alpha hinj
    fun m hm => ⟨lt_trans hc1 (hprops m hm).1.1, (hprops m hm).1.2⟩
  -- above
  have hQna : (-Qc).eval alpha < 0 := by rw [eval_neg]; linarith
  obtain ⟨Ma, mu, hpropsA, htendA⟩ :=
    PDT.SalemEndgame.pisot_ladder_above Pr G (-Qc) alpha halpha hfacR hG hQna
  have hinjA : Set.InjOn mu (Set.Ici Ma) :=
    PDT.SalemEndgame.injOn_of_strict_anti_step mu Ma fun m hm => (hpropsA m hm).2.2.2
  obtain ⟨Ma', hMMa', hndA⟩ :=
    PDT.SalemEndgame.eventually_nondegenerate mu Ma (alpha + 1) hinjA
      fun m hm => ⟨lt_trans halpha (hpropsA m hm).1.1, (hpropsA m hm).1.2⟩
  refine ⟨max (max M' Ma') 2, le_max_right _ _, lam, mu, fun n hn => ?_, htend, htendA, ?_, ?_⟩
  · have hn1 : M' ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : Ma' ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 : 2 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨⟨hgtc, hlta⟩, hroot, -, hstep⟩ := hprops n (le_trans hMM' hn1)
    obtain ⟨⟨hgta, -⟩, hrootA, -, hstepA⟩ := hpropsA n (le_trans hMMa' hn2)
    obtain ⟨hZ, htr⟩ := hnd n hn1
    obtain ⟨hZA, htrA⟩ := hndA n hn2
    exact ⟨certB n hn3 _ (lt_trans hc1 hgtc) hroot hZ htr, hroot, hlta, hstep,
      certA n hn3 _ (lt_trans halpha hgta) hrootA hZA htrA, hrootA, hgta, hstepA⟩
  · refine rate_core Pr G Qc halpha hfacR hGa htend ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    have h := (hprops n hn).2.1
    rwa [PDT.PisotLadder.eval_family] at h
  · refine rate_core Pr G (-Qc) halpha hfacR hGa htendA ?_
    filter_upwards [eventually_ge_atTop Ma] with n hn
    have h := (hpropsA n hn).2.1
    rwa [PDT.PisotLadder.eval_family] at h

/-! ### The general rate along Salem's construction -/

/-- **Salem's construction with its rate.** Under the hypotheses of version 1's
`salem_construction_two_sided` — the Pisot pattern and `P(1/α) ≠ 0` — with `e = ±1` the sign
of `P(1/α)`: `P′(α) > 0`; every sequence of roots of `XⁿP + c·P*` converging to `α` has
`(α − λ_n)·αⁿ → c·P*(α)/P′(α)`; and Salem's two ladders exist as sequences of Salem numbers
for all `n ≥ N`, with `(α − λ⁻_n)·αⁿ → e·P*(α)/P′(α) > 0` below and
`(α − λ⁺_n)·αⁿ → −e·P*(α)/P′(α)` above. -/
theorem salem_rate
    (Pz : Polynomial ℤ) (hmonic : Pz.Monic)
    (alpha : ℝ) (halpha : 1 < alpha)
    (inside : Multiset ℂ) (hin : ∀ r ∈ inside, ‖r‖ < 1)
    (hconj : inside.map (starRingEnd ℂ) = inside)
    (hfacC : Pz.map (Int.castRingHom ℂ) = PDT.SalemCircle.P alpha inside)
    (hnondeg : (Pz.map (Int.castRingHom ℝ)).eval alpha⁻¹ ≠ 0) :
    0 < (Pz.derivative.map (Int.castRingHom ℝ)).eval alpha ∧
    (∀ (c : ℝ) (lam : ℕ → ℝ), Tendsto lam atTop (𝓝 alpha) →
      (∀ᶠ n in atTop, lam n ^ n * (Pz.map (Int.castRingHom ℝ)).eval (lam n)
        + c * (Pz.reverse.map (Int.castRingHom ℝ)).eval (lam n) = 0) →
      Tendsto (fun n : ℕ => (alpha - lam n) * alpha ^ n) atTop
        (𝓝 (c * (Pz.reverse.map (Int.castRingHom ℝ)).eval alpha
          / (Pz.derivative.map (Int.castRingHom ℝ)).eval alpha))) ∧
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      0 < (e : ℝ) * (Pz.map (Int.castRingHom ℝ)).eval alpha⁻¹ ∧
      0 < (e : ℝ) * (Pz.reverse.map (Int.castRingHom ℝ)).eval alpha ∧
      ∃ N : ℕ, 2 ≤ N ∧ ∃ lamB lamA : ℕ → ℝ,
        (∀ n : ℕ, N ≤ n →
          PDT.SalemEndgame.IsSalem (lamB n) ∧
          ((X ^ n * Pz + C e * Pz.reverse).map (Int.castRingHom ℝ)).eval (lamB n) = 0 ∧
          lamB n < alpha ∧ lamB n < lamB (n + 1) ∧
          PDT.SalemEndgame.IsSalem (lamA n) ∧
          ((X ^ n * Pz - C e * Pz.reverse).map (Int.castRingHom ℝ)).eval (lamA n) = 0 ∧
          alpha < lamA n ∧ lamA (n + 1) < lamA n) ∧
        Tendsto lamB atTop (𝓝 alpha) ∧ Tendsto lamA atTop (𝓝 alpha) ∧
        Tendsto (fun n : ℕ => (alpha - lamB n) * alpha ^ n) atTop
          (𝓝 ((e : ℝ) * (Pz.reverse.map (Int.castRingHom ℝ)).eval alpha
            / (Pz.derivative.map (Int.castRingHom ℝ)).eval alpha)) ∧
        Tendsto (fun n : ℕ => (alpha - lamA n) * alpha ^ n) atTop
          (𝓝 (-((e : ℝ) * (Pz.reverse.map (Int.castRingHom ℝ)).eval alpha)
            / (Pz.derivative.map (Int.castRingHom ℝ)).eval alpha)) := by
  classical
  have hapos : (0 : ℝ) < alpha := by linarith
  have ha0 : alpha ≠ 0 := ne_of_gt hapos
  set Pr := Pz.map (Int.castRingHom ℝ) with hPr
  set Prev := Pz.reverse.map (Int.castRingHom ℝ) with hPrev
  have hPrMonic : Pr.Monic := hmonic.map _
  have hPrDeg : Pr.natDegree = inside.card + 1 := by
    rw [hPr, hmonic.natDegree_map]
    exact PDT.SalemArith.Pz_natDegree Pz hmonic alpha inside hfacC
  have hPrAlpha : Pr.eval alpha = 0 := by
    have h1 : (((Pr.eval alpha : ℝ)) : ℂ) = (Pz.map (Int.castRingHom ℂ)).eval ((alpha : ℂ)) :=
      (PDT.SalemEndgame.eval_int_transfer Pz alpha).symm
    rw [hfacC, PDT.SalemCircle.eval_P, sub_self, zero_mul] at h1
    exact_mod_cast h1
  have hQrRev : Prev = Pr.reflect (inside.card + 1) := by
    rw [hPrev, hPr, ← hPrDeg, hPr, Polynomial.reflect_map]
    congr 1
    rw [hmonic.natDegree_map]
    rfl
  have heId : Prev.eval alpha = alpha ^ (inside.card + 1) * Pr.eval alpha⁻¹ := by
    rw [hQrRev]
    exact PDT.SalemEndgame.reflect_eval_eq Pr ha0 (inside.card + 1) (le_of_eq hPrDeg)
  have he_ne : Prev.eval alpha ≠ 0 := by
    rw [heId]; exact mul_ne_zero (pow_ne_zero _ ha0) hnondeg
  have hpowpos : (0 : ℝ) < alpha ^ (inside.card + 1) := pow_pos hapos _
  obtain ⟨G, hfacR⟩ : ∃ G : Polynomial ℝ, Pr = (X - C alpha) * G :=
    ⟨_, (Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hPrAlpha).symm⟩
  have hGmonic : G.Monic :=
    (Polynomial.monic_X_sub_C alpha).of_mul_monic_left (hfacR ▸ hPrMonic)
  have hGmapC : G.map (algebraMap ℝ ℂ) = (inside.map fun r => X - C r).prod := by
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero ((alpha : ℂ)))
    calc (X - C ((alpha : ℂ))) * G.map (algebraMap ℝ ℂ)
        = ((X - C alpha) * G).map (algebraMap ℝ ℂ) := by
          rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
            Polynomial.map_C, Complex.coe_algebraMap]
      _ = Pr.map (algebraMap ℝ ℂ) := by rw [← hfacR]
      _ = Pz.map (Int.castRingHom ℂ) := PDT.SalemEndgame.map_int_real_complex Pz
      _ = PDT.SalemCircle.P alpha inside := hfacC
      _ = (X - C ((alpha : ℂ))) * (inside.map fun r => X - C r).prod := rfl
  have hG : ∀ x : ℝ, 1 ≤ x → 0 < G.eval x :=
    PDT.SalemEndgame.G_pos G hGmonic inside hin hGmapC
  -- the derivative at `α` is `G(α) > 0`
  have hder : (Pz.derivative.map (Int.castRingHom ℝ)).eval alpha = G.eval alpha := by
    rw [← Polynomial.derivative_map, ← hPr, hfacR]
    simp [derivative_mul]
  have hGa : 0 < G.eval alpha := hG alpha halpha.le
  -- the certificates
  have certP : ∀ m : ℕ, 2 ≤ m → ∀ tau : ℝ, 1 < tau → (X ^ m * Pr + Prev).eval tau = 0 →
      (∀ n : ℤ, tau ≠ (n : ℝ)) → (∀ n : ℤ, tau + tau⁻¹ ≠ (n : ℝ)) →
      PDT.SalemEndgame.IsSalem tau :=
    fun m hm tau htau hroot hτZ hτtr =>
      PDT.SalemEndgame.isSalem_of_plus_root Pz hmonic alpha halpha inside hin hconj hfacC
        m hm tau htau hroot hτZ hτtr
  have certM : ∀ m : ℕ, 2 ≤ m → ∀ tau : ℝ, 1 < tau → (X ^ m * Pr + -Prev).eval tau = 0 →
      (∀ n : ℤ, tau ≠ (n : ℝ)) → (∀ n : ℤ, tau + tau⁻¹ ≠ (n : ℝ)) →
      PDT.SalemEndgame.IsSalem tau := by
    intro m hm tau htau hroot hτZ hτtr
    refine PDT.SalemEndgame.isSalem_of_minus_root Pz hmonic alpha halpha inside hin hconj
      hfacC m hm tau htau ?_ hτZ hτtr
    rw [sub_eq_add_neg]; exact hroot
  have certP' : ∀ m : ℕ, 2 ≤ m → ∀ tau : ℝ, 1 < tau →
      (X ^ m * Pr + -(-Prev)).eval tau = 0 →
      (∀ n : ℤ, tau ≠ (n : ℝ)) → (∀ n : ℤ, tau + tau⁻¹ ≠ (n : ℝ)) →
      PDT.SalemEndgame.IsSalem tau := by
    intro m hm tau htau hroot; rw [neg_neg] at hroot; exact certP m hm tau htau hroot
  refine ⟨by rw [hder]; exact hGa, fun c lam hlim hroot => ?_, ?_⟩
  · rw [hder]
    have h := rate_core Pr G (C c * Prev) halpha hfacR hGa.ne' hlim (by
      filter_upwards [hroot] with n hn
      rw [eval_mul, eval_C]; exact hn)
    rwa [eval_mul, eval_C] at h
  -- the sign fork
  rcases lt_or_lt_iff_ne.mpr he_ne with hneg | hpos
  · -- `P*(α) < 0`: `e = −1`
    have hPneg : Pr.eval alpha⁻¹ < 0 := by
      have h := hneg
      rw [heId] at h
      rcases mul_neg_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · exact absurd h1 (not_lt.mpr hpowpos.le)
    have hQca : 0 < (-Prev).eval alpha := by rw [eval_neg]; linarith
    obtain ⟨N, hN, lamB, lamA, hall, htB, htA, hrB, hrA⟩ :=
      two_ladders alpha halpha Pr G (-Prev) hfacR hG hQca certM certP'
    refine ⟨-1, Or.inr rfl, by push_cast; linarith, by push_cast; linarith,
      N, hN, lamB, lamA, fun n hn => ?_, htB, htA, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hall n hn
      refine ⟨h1, ?_, h3, h4, h5, ?_, h7, h8⟩
      · rw [PDT.SalemPisot.eval_signed_family]
        rw [PDT.PisotLadder.eval_family, eval_neg] at h2
        push_cast; linarith
      · rw [PDT.SalemPisot.eval_signed_family_sub]
        rw [PDT.PisotLadder.eval_family, eval_neg, eval_neg, neg_neg] at h6
        push_cast; linarith
    · rw [hder]; convert hrB using 2; rw [eval_neg]; push_cast; ring
    · rw [hder]; convert hrA using 2; rw [eval_neg, eval_neg]; push_cast; ring
  · -- `P*(α) > 0`: `e = +1`
    have hPpos : 0 < Pr.eval alpha⁻¹ := by
      have h := hpos
      rw [heId] at h
      rcases mul_pos_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · exact absurd h1 (not_lt.mpr hpowpos.le)
    obtain ⟨N, hN, lamB, lamA, hall, htB, htA, hrB, hrA⟩ :=
      two_ladders alpha halpha Pr G Prev hfacR hG hpos certP certM
    refine ⟨1, Or.inl rfl, by push_cast; linarith, by push_cast; linarith,
      N, hN, lamB, lamA, fun n hn => ?_, htB, htA, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hall n hn
      refine ⟨h1, ?_, h3, h4, h5, ?_, h7, h8⟩
      · rw [PDT.SalemPisot.eval_signed_family]
        rw [PDT.PisotLadder.eval_family] at h2
        push_cast; linarith
      · rw [PDT.SalemPisot.eval_signed_family_sub]
        rw [PDT.PisotLadder.eval_family, eval_neg] at h6
        push_cast; linarith
    · rw [hder]; convert hrB using 2; push_cast; ring
    · rw [hder]; convert hrA using 2; rw [eval_neg]; push_cast; ring


/-! ### The `E_m` instance: `P = X³ − X − 1` -/

/-- The reversal of `X³ − X − 1` is `−(X³ + X² − 1)`, over any nontrivial commutative
ring. -/
theorem cubic_reverse {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 3 - X - 1 : R[X]).reverse = -(X ^ 3 + X ^ 2 - 1) := by
  have hdeg : (X ^ 3 - X - 1 : R[X]).natDegree = 3 := by compute_degree!
  rw [reverse, hdeg, reflect_sub, reflect_sub, reflect_monomial, reflect_one,
    show (X : R[X]) = X ^ 1 from (pow_one X).symm, reflect_monomial]
  rw [revAt_le (by norm_num), revAt_le (by norm_num)]
  norm_num
  ring

section Cubic

open PDT.SalemFamily

variable {rho : ℝ} (hrho : rho ^ 3 = rho + 1)
include hrho

omit hrho in
/-- The real evaluation of the minus family `X^m·P − P*` at `P = X³ − X − 1`. -/
theorem cubic_minus_eval (m : ℕ) (x : ℝ) :
    ((X ^ m * (X ^ 3 - X - 1 : ℤ[X]) - (X ^ 3 - X - 1 : ℤ[X]).reverse).map
      (Int.castRingHom ℝ)).eval x = x ^ m * (x ^ 3 - x - 1) + (x ^ 3 + x ^ 2 - 1) := by
  rw [cubic_reverse]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, eval_sub, eval_mul, eval_pow,
    eval_neg, eval_add, eval_X, eval_one]
  ring

omit hrho in
/-- The rung equation `χ_{k+7}(x) = 0` is the minus family at `m = k + 8`. -/
theorem chi_eq_cubic_minus (k : ℕ) (x : ℝ) :
    chi (k + 7) x = ((X ^ (k + 8) * (X ^ 3 - X - 1 : ℤ[X]) - (X ^ 3 - X - 1 : ℤ[X]).reverse).map
      (Int.castRingHom ℝ)).eval x := by
  rw [cubic_minus_eval, chi, PDT.SalemFamily.P, Pstar, show k + 7 + 1 = k + 8 by omega]

/-- **`μ_k` is the only real root `> 1`.** Every real `y > 1` with `χ_{k+7}(y) = 0` equals
`μ_k`: by the minus-family trichotomy of `PdtSalemMinus`, every complex root of
`X^(k+8)·P − P*` is unimodular, `μ_k`, or `μ_k⁻¹`. -/
theorem chi_root_unique (k : ℕ) {y : ℝ} (hy1 : 1 < y) (hy : chi (k + 7) y = 0) :
    y = mu rho k := by
  have hrho1 : 1 < rho := one_lt_of_cubic hrho
  obtain ⟨inside, hin, hconj, hfacC⟩ := PDT.SalemInstances.plastic_pattern rho hrho
  have hcard : inside.card = 2 := by
    have h := PDT.SalemArith.Pz_natDegree _ PDT.SalemInstances.cubic_monic rho inside hfacC
    rw [PDT.SalemInstances.cubic_natDegree] at h
    omega
  have hQmap := PDT.SalemArith.reverse_bridge _ PDT.SalemInstances.cubic_monic rho inside hfacC
  have hmap := PDT.SalemMinus.family_map_C_minus (X ^ 3 - X - 1 : ℤ[X]) rho inside hfacC
    _ hQmap (k + 8)
  have hC : ∀ x : ℝ, chi (k + 7) x = 0 →
      (PDT.SalemMinus.Rm rho inside (k + 8)).eval ((x : ℂ)) = 0 := by
    intro x hx
    rw [← hmap, PDT.SalemEndgame.eval_int_transfer, ← chi_eq_cubic_minus, hx,
      Complex.ofReal_zero]
  have hmu1 : 1 < mu rho k := lam_gt_one hrho (by omega)
  have htri := PDT.SalemMinus.salem_root_trichotomy_minus rho inside hrho1 hin hconj (k + 8)
    (by omega) (by omega) (mu rho k) hmu1 (hC _ (mu_root hrho k)) (y : ℂ) (hC y hy)
  have hyn : ‖(y : ℂ)‖ = y := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rcases htri with h | h | h
  · rw [hyn] at h; linarith
  · exact_mod_cast h
  · exfalso
    have h' : y = (mu rho k)⁻¹ := by exact_mod_cast h
    have : (mu rho k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hmu1
    linarith

/-- **`μ_k` is a Salem number**: the minus-family certificate of `PdtSalemEndgame` at the
plastic pattern. -/
theorem mu_isSalem (k : ℕ) : PDT.SalemEndgame.IsSalem (mu rho k) := by
  have hrho1 : 1 < rho := one_lt_of_cubic hrho
  have hrho2 : rho < 2 := rho_lt_two hrho
  set tau := mu rho k with htau_def
  have ht1 : 1 < tau := lam_gt_one hrho (by omega)
  have ht2 : tau < rho := mu_lt_rho hrho k
  obtain ⟨inside, hin, hconj, hfacC⟩ := PDT.SalemInstances.plastic_pattern rho hrho
  have hroot : (X ^ (k + 8) * ((X ^ 3 - X - 1 : Polynomial ℤ).map (Int.castRingHom ℝ))
      - (X ^ 3 - X - 1 : Polynomial ℤ).reverse.map (Int.castRingHom ℝ)).eval tau = 0 := by
    have h := mu_root hrho k
    rw [chi_eq_cubic_minus, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X] at h
    exact h
  have hZ : ∀ n : ℤ, tau ≠ (n : ℝ) := by
    intro n hn
    have h1 : (1 : ℝ) < n := hn ▸ ht1
    have h2 : (n : ℝ) < 2 := hn ▸ (ht2.trans hrho2)
    have h1' : (1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 2 := by exact_mod_cast h2
    omega
  have htr : ∀ n : ℤ, tau + tau⁻¹ ≠ (n : ℝ) := by
    intro n hn
    have hu0 : 0 < tau⁻¹ := inv_pos.mpr (by linarith)
    have hu : tau * tau⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have hu1 : tau⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
    have hsq : 0 < (tau - 1) ^ 2 * tau⁻¹ := mul_pos (pow_pos (by linarith) 2) hu0
    have h2 : (2 : ℝ) < n := by rw [← hn]; nlinarith
    have h3 : (n : ℝ) < 3 := by rw [← hn]; linarith
    have h2' : (2 : ℤ) < n := by exact_mod_cast h2
    have h3' : n < 3 := by exact_mod_cast h3
    omega
  exact PDT.SalemEndgame.isSalem_of_minus_root (X ^ 3 - X - 1 : Polynomial ℤ)
    PDT.SalemInstances.cubic_monic rho hrho1 inside hin hconj hfacC (k + 8) (by omega)
    tau ht1 hroot hZ htr

/-- **The `E_m` rate, read off from `salem_rate`** (`c = −1`):
`(ρ − μ_k)·ρ^(k+8) → (ρ³ + ρ² − 1)/(3ρ² − 1) = (ρ² + ρ)/(3ρ² − 1)`. -/
theorem mu_rate :
    Tendsto (fun k : ℕ => (rho - mu rho k) * rho ^ (k + 8)) atTop
      (𝓝 ((rho ^ 2 + rho) / (3 * rho ^ 2 - 1))) := by
  have hrho1 : 1 < rho := one_lt_of_cubic hrho
  obtain ⟨inside, hin, hconj, hfacC⟩ := PDT.SalemInstances.plastic_pattern rho hrho
  have hnd : ((X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom ℝ)).eval rho⁻¹ ≠ 0 := by
    have hr0 : 0 < rho := by linarith
    have hi1 : rho⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrho1
    have hi0 : 0 < rho⁻¹ := inv_pos.mpr hr0
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_sub, eval_pow, eval_X, eval_one]
    nlinarith [pow_pos hi0 3, pow_lt_one₀ hi0.le hi1 (by norm_num : (3 : ℕ) ≠ 0)]
  obtain ⟨-, huniv, -⟩ := salem_rate (X ^ 3 - X - 1 : ℤ[X]) PDT.SalemInstances.cubic_monic
    rho hrho1 inside hin hconj hfacC hnd
  set s : ℕ → ℝ := fun n => mu rho (n - 8) with hs
  have hst : Tendsto s atTop (𝓝 rho) :=
    (mu_tendsto hrho).comp (tendsto_sub_atTop_nat 8)
  have hroot : ∀ᶠ n in atTop, s n ^ n * ((X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom ℝ)).eval (s n)
      + (-1) * ((X ^ 3 - X - 1 : ℤ[X]).reverse.map (Int.castRingHom ℝ)).eval (s n) = 0 := by
    filter_upwards [eventually_ge_atTop 8] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := mu_root hrho k
    rw [chi_eq_cubic_minus, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, eval_sub, eval_mul, eval_pow, eval_X] at h
    simp only [hs, show k + 8 - 8 = k by omega]
    linear_combination h
  have h := (Filter.tendsto_add_atTop_iff_nat 8).mpr (huniv (-1) s hst hroot)
  have hval : (-1) * ((X ^ 3 - X - 1 : ℤ[X]).reverse.map (Int.castRingHom ℝ)).eval rho
      / ((X ^ 3 - X - 1 : ℤ[X]).derivative.map (Int.castRingHom ℝ)).eval rho
      = (rho ^ 2 + rho) / (3 * rho ^ 2 - 1) := by
    rw [cubic_reverse]
    simp only [derivative_sub, derivative_X_pow, derivative_X, derivative_one,
      Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_sub, eval_neg, eval_add, eval_mul, eval_pow, eval_X, eval_one]
    congr 1
    · linear_combination hrho
    · simp only [Polynomial.map_C, Polynomial.map_zero, eval_C, eval_zero]
      simp
  rw [hval] at h
  refine h.congr (fun k => ?_)
  simp only [hs, show k + 8 - 8 = k by omega]

end Cubic


end

end SalemRate

/-! ### Axiom audit -/

#print axioms SalemRate.rate_core
#print axioms SalemRate.rate_of_roots
#print axioms SalemRate.salem_rate
#print axioms SalemRate.chi_root_unique
#print axioms SalemRate.mu_isSalem
#print axioms SalemRate.mu_rate
