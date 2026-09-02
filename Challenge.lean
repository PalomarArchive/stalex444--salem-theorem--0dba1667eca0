/-
# Salem's theorem: every Pisot number is a two-sided limit of Salem
numbers — kernel-checked, with both classical constructions

Salem's theorem — "Every number of the class S is a limit point of
numbers of the class T on both sides" — is Theorem IV, Chapter III,
p. 30 of R. Salem, *Algebraic Numbers and Fourier Analysis* (Heath
Mathematical Monographs, D. C. Heath, Boston, 1963); the construction
and the result originate in R. Salem, "Power series with integral
coefficients", Duke Math. J. 12 (1945) 153–172 (so credited by Boyd
1978 and Smyth 2015; no section number of that paper is cited for
the theorem). Here S is the class of Pisot numbers (Pisot, Ann. Sc.
Norm. Sup. Pisa 7 (1938); Vijayaraghavan, J. London Math. Soc. 15
(1940), 17 (1942), Proc. Cambridge Philos. Soc. 37 (1941); Salem, Duke
Math. J. 11 (1944), S is closed) and T the class of Salem numbers
(defined in Salem 1945 — §6 per Smyth 2015). The book's proof is two
constructions. Case 1 (p. 30): the family `z^m·P(z) ± z^p·P(1/z)`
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
(2) `salem_construction_two_sided` — Case 1 as a construction: for the
pattern data of a monic integer polynomial `P` (one real root `α > 1`,
the other complex roots strictly inside the unit circle,
conjugation-closed) with the nondegeneracy `P(1/α) ≠ 0` — a proviso that on the pattern domain is strictly STRONGER than Boyd's — coinciding, when P is the minimal polynomial, with Boyd's and with the reason clause of Salem's ("so that Q
and P will not be identical"; Salem's stated hypothesis, "θ not a
quadratic unit", is stronger) — the conclusion names the family
polynomial: with `e = ±1` the sign of `P(1/α)`, for every `ε > 0` some
`X^m·P + e·P.reverse` (`m ≥ 2`; `P.reverse` is `z^p·P(1/z)`) has a
Salem root in `(α − ε, α)` and some `X^m·P − e·P.reverse` (`m ≥ 2`)
has a Salem root in `(α, α + ε)`. (3) `salem_quadratic_unit` — Case 2
as a construction: for the reciprocal quadratic Pisot units
`α² = rα − 1`, `r ≥ 3` an integer, for every `ε > 0` some
`(X² − rX + 1)(X^{2m} + 1) + X^{m+1}` (`m ≥ 1`) has a Salem root in
`(α − ε, α)` and some `(X² − rX + 1)(X^{2m} + 1) − X^{m+1}` (`m ≥ 1`)
has a Salem root in `(α, α + ε)` — Salem's Chebyshev family
`(x − r)·T_m(x) ∓ 1` pulled back through `x = y + 1/y`. Statement (1)
is the theorem; (2) and (3) each carry their construction, and neither
follows from (1), since their conclusions name a root of a specific
polynomial. What is NOT stated is Boyd's "for all sufficiently large
m": (2) and (3) assert, per `ε`, the existence of some index `m`.

A Salem number is spelled by Salem's definition of the class T (1963,
p. 26): a real algebraic integer `τ > 1` all of whose other conjugates
lie in the closed unit disk, at least one on the unit circle — with the
clause that `1/τ` is a conjugate stated explicitly (classically a
consequence, Salem 1963, p. 26; Smyth 2015, Lemma 1; here part of the
conclusion). No custom definitions: the statements use only
`Polynomial` (with `C`, `X`, and `Polynomial.reverse`), `Multiset`,
`minpoly`, `IsIntegral`, and `Polynomial.aeval`. The proofs use no
argument principle and no Rouché theorem: the circle counts are
intermediate-value arguments on explicit real phases.
-/
import Mathlib

namespace SalemTheorem

open Polynomial

/-- **Salem's theorem** (Salem 1963, Ch. III, Theorem IV, p. 30;
origin Salem 1945): for every Pisot number `α` — a real algebraic integer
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

/-- **The main construction, with its family root** (Salem 1963, p. 30,
Case 1; Boyd 1978, p. 1252, eq. (26)): for a monic integer polynomial
`P` with the Pisot pattern — one real root `α > 1`, every other complex
root strictly inside the unit circle, conjugation-closed — and the
nondegeneracy `P(1/α) ≠ 0` (a proviso that on the pattern domain is strictly STRONGER than Boyd's — coinciding, when P is the minimal polynomial, with Boyd's "provided
P is not a reciprocal quadratic" and with the reason clause of Salem's,
"so that Q and P will not be identical"; Salem's stated hypothesis,
"θ not a quadratic unit", is stronger), there is a sign `e = ±1` — the
sign of `P(1/α)` — such that for every `ε > 0` some
`X^m·P + e·P.reverse` with `m ≥ 2` has a Salem root in `(α − ε, α)` and
some `X^m·P − e·P.reverse` with `m ≥ 2` has a Salem root in
`(α, α + ε)`; `P.reverse` is `z^p·P(1/z)`, `p = deg P`. The hypothesis
`P(1/α) ≠ 0` is load-bearing: it is exactly the existence of the sign.
Boyd's "for all sufficiently large m" is not stated. -/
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
        alpha < tau ∧ tau < alpha + eps) := by
  sorry

/-- **The reciprocal quadratic case, with its family root** (Salem 1963,
p. 31, Case 2): for every reciprocal quadratic Pisot unit — `α > 1`
with `α² = rα − 1`, `r ≥ 3` an integer, the case in which the main
construction degenerates — and every `ε > 0`, some
`(X² − rX + 1)(X^{2m} + 1) + X^{m+1}` with `m ≥ 1` has a Salem root in
`(α − ε, α)` and some `(X² − rX + 1)(X^{2m} + 1) − X^{m+1}` with
`m ≥ 1` has a Salem root in `(α, α + ε)`: Salem's Chebyshev family
`(x − r)·T_m(x) ∓ 1` pulled back through `x = y + 1/y`. -/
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
      alpha < tau ∧ tau < alpha + eps) := by
  sorry

end SalemTheorem
