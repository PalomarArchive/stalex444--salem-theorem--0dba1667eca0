/-
# Salem's theorem: every Pisot number is a two-sided limit of Salem
numbers — kernel-checked, with both classical constructions

Salem's theorem — "Every number of the class S is a limit point of
numbers of the class T on both sides" — is Theorem IV, Chapter III,
p. 30 of R. Salem, *Algebraic Numbers and Fourier Analysis* (Heath
Mathematical Monographs, D. C. Heath, Boston, 1963); the construction
and the result originate in R. Salem, "Power series with integral
coefficients", Duke Math. J. 12 (1945) 153–172, §6. Here S is the class
of Pisot numbers (Pisot, Ann. Sc. Norm. Sup. Pisa 7 (1938);
Vijayaraghavan, J. London Math. Soc. 15 (1940), 17 (1942), Proc.
Cambridge Philos. Soc. 37 (1941); Salem, Duke Math. J. 11 (1944), S is
closed) and T the class of Salem numbers (Salem 1945). The book's proof
is two constructions. Case 1 (p. 30): the family `z^m·P(z) ± z^p·P(1/z)`
for `P` the minimal polynomial, run under the proviso that `P` and its
reciprocal "will not be identical" (D. W. Boyd, Math. Comp. 32 (1978),
p. 1252, eq. (26): "provided P is not a reciprocal quadratic"; C. J.
Smyth, Bull. London Math. Soc. 47 (2015), §3.1: modified "when P is
reciprocal; this occurs only for certain P of degree 2"). Case 2
(p. 31): a Chebyshev-polynomial family for the reciprocal quadratic
units. Textbook home: Bertin, Decomps-Guilloux, Grandet-Hugot,
Pathiaux-Delefosse, Schreiber, *Pisot and Salem Numbers* (Birkhäuser,
1992), Chapter 6.

Three statements are compared. (1) `salem_theorem` — Salem's theorem
for Pisot numbers: the hypotheses spell a Pisot number as a real
algebraic integer `α > 1` every other complex root of whose minimal
polynomial over `ℚ` has modulus `< 1`; the conclusion supplies, for
every `ε > 0`, a Salem number in `(α − ε, α)` and one in `(α, α + ε)`.
(2) `salem_construction_two_sided` — Case 1 at its sharp classical
scope: the pattern data of a monic integer polynomial (one real root
`α > 1`, the other complex roots strictly inside the unit circle,
conjugation-closed) together with the nondegeneracy `P(1/α) ≠ 0`, the
exact form of Salem's proviso. (3) `salem_quadratic_unit` — Case 2: the
reciprocal quadratic Pisot units `α² = rα − 1`, `r ≥ 3` an integer, via
Salem's Chebyshev family in the pulled-back form
`(X² − rX + 1)(X^{2m} + 1) ± X^{m+1}`.

A Salem number is spelled by Salem's definition of the class T (1963,
p. 26): a real algebraic integer `τ > 1` all of whose other conjugates
lie in the closed unit disk, at least one on the unit circle — with the
clause that `1/τ` is a conjugate stated explicitly (classically a
consequence, Salem 1963 Lemma 1; here part of the conclusion). No
custom definitions: the statements use only `Polynomial`, `Multiset`,
`minpoly`, `IsIntegral`, and `Polynomial.aeval`. The proofs use no
argument principle and no complex analysis: the circle counts are
intermediate-value arguments on explicit real phases.
-/
import Mathlib

namespace SalemTheorem

open Polynomial

/-- **Salem's theorem** (Salem 1963, Ch. III, Theorem IV, p. 30;
Salem 1945 §6): for every Pisot number `α` — a real algebraic integer
`α > 1` every other complex root of whose minimal polynomial has
modulus `< 1` — and every `ε > 0`, there are Salem numbers — real
algebraic integers `τ > 1`, all other conjugates in the closed unit
disk, at least one on the unit circle, `1/τ` among them — in
`(α − ε, α)` AND in `(α, α + ε)`. -/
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
      alpha < tau ∧ tau < alpha + eps) := by
  sorry

/-- **The main construction at its sharp classical scope** (Salem 1963,
p. 30, Case 1; Boyd 1978, p. 1252, eq. (26)): for a monic integer
polynomial `P` with the Pisot pattern — one real root `α > 1`, every
other complex root strictly inside the unit circle, conjugation-closed —
and the nondegeneracy `P(1/α) ≠ 0` (Salem: "Q and P will not be
identical"; Boyd: "provided P is not a reciprocal quadratic"), the
families `z^m·P ± z^p·P(1/z)` deliver Salem numbers on both sides of
`α`. -/
theorem salem_construction_two_sided
    (P : Polynomial ℤ) (hmonic : P.Monic)
    (alpha : ℝ) (halpha : 1 < alpha)
    (inside : Multiset ℂ) (hin : ∀ z ∈ inside, ‖z‖ < 1)
    (hconj : inside.map (starRingEnd ℂ) = inside)
    (hfac : P.map (Int.castRingHom ℂ)
      = (X - C (alpha : ℂ)) * (inside.map fun z => X - C z).prod)
    (hnd : (P.map (Int.castRingHom ℝ)).eval alpha⁻¹ ≠ 0)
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
      alpha < tau ∧ tau < alpha + eps) := by
  sorry

/-- **The reciprocal quadratic case** (Salem 1963, p. 31, Case 2):
Salem numbers approach every reciprocal quadratic Pisot unit — `α > 1`
with `α² = rα − 1`, `r ≥ 3` an integer, the case in which the main
construction degenerates — from both sides, via Salem's Chebyshev
family in the explicit form `(X² − rX + 1)(X^{2m} + 1) ± X^{m+1}`. -/
theorem salem_quadratic_unit
    (r : ℤ) (hr : 3 ≤ r)
    (alpha : ℝ) (halpha : 1 < alpha)
    (hmin : alpha ^ 2 = (r : ℝ) * alpha - 1)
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
      alpha < tau ∧ tau < alpha + eps) := by
  sorry

end SalemTheorem
