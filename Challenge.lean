module
public import Mathlib

@[expose] public section
/-
# Salem's theorem: every Pisot number is a two-sided limit of Salem
numbers, with the rate of approach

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

This challenge compares exactly these six statements; version 1
compared the first three, which are unchanged. (1) `salem_theorem` — Salem's theorem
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
polynomial. What (2) and (3) do NOT state is Boyd's "for all sufficiently large
m": they assert, per `ε`, the existence of some index `m`; statement (5)
states it for Case 1.

A Salem number is spelled by Salem's definition of the class T (1963,
p. 26): a real algebraic integer `τ > 1` all of whose other conjugates
lie in the closed unit disk, at least one on the unit circle — with the
clause that `1/τ` is a conjugate stated explicitly (classically a
consequence, Salem 1963, p. 26; Smyth 2015, Lemma 1; here part of the
conclusion). Statements (1)–(5) use no custom definitions: only
`Polynomial` (with `C`, `X`, `Polynomial.reverse` and `Polynomial.derivative`),
`Multiset`, `minpoly`, `IsIntegral`, `Polynomial.aeval` and `Filter.Tendsto`.
The proofs use no argument principle and no Rouché theorem: the circle counts are
intermediate-value arguments on explicit real phases.

Version 2 adds three statements: (4), the classical reciprocal/Pisot
dichotomy; (5), the rate of approach along Salem's construction, for every
pattern polynomial; and (6), its instance at the smallest Pisot number, with the
explicit constant.
(4) `pisot_salem_dichotomy` — the classical dichotomy behind Salem's
definition of the class T (Smyth 2015, Lemma 1, after Salem 1963, p. 26;
Hironaka 2006, §3.3): for `P ∈ ℤ[X]` monic, irreducible over `ℚ`, of
degree `≥ 3`, with a real root `λ > 1` and every other complex root in
`‖z‖ ≤ 1`, `P` is reciprocal iff it has a root on the unit circle, and
non-reciprocal iff every other root is strictly inside. The degree
hypothesis cannot be dropped: `X² − 3X + 1`, the smallest member of the
reciprocal Pisot family `X² − aX + 1` (`a ≥ 3`), has no root on the circle.
(5) `salem_rate` — under the hypotheses of (2), with `P* = P.reverse`,
`P′ = P.derivative` and `e = ±1` the sign of `P(1/α)`: `P′(α) > 0`; for
every real `c`, every sequence `λ_n → α` of roots of `XⁿP + c·P*` satisfies
`(α − λ_n)·αⁿ → c·P*(α)/P′(α)` (the coefficient carries the construction's
own sign `c`, not `−c`; the limit has the sign of `c·P(1/α)`); and for all `n ≥ N`
Salem's two ladders exist as Salem roots `λ⁻_n < α` of `XⁿP + e·P*`
(increasing) and `λ⁺_n > α` of `XⁿP − e·P*` (decreasing), both converging to `α`, with
`(α − λ⁻_n)·αⁿ → e·P*(α)/P′(α) > 0` and
`(α − λ⁺_n)·αⁿ → −e·P*(α)/P′(α)`. The identity behind (5) is the one in the
proof of Theorem 13 of E. Hironaka, "Salem–Boyd sequences and Hopf
plumbing", Osaka J. Math. 43 (2006), p. 507, read along roots `λ_n → α`
(exact as printed for `tⁿP − P*`, i.e. `c = −1`; for `tⁿP + P*` its right
side takes a factor `−1`). (6) `rate_law` — the instance at the plastic
number `ρ = 1.3247…` (`ρ³ = ρ + 1`, the smallest Pisot number, Siegel
1944), `P = X³ − X − 1`, `c = −1`: the `E_m` polynomial
`X^(m−2)(X³ − X − 1) + (X³ + X² − 1)` (which is `(X − 1)·E_m(X)`, the
Coxeter polynomial of `E_m`, Gross–Hironaka–McMullen, J. Number Theory 129
(2009), Cor. 4.3) has for `m ≥ 10` exactly one real root `λ_m > 1`, which is
a Salem number below `ρ`, and `(ρ − λ_m)·ρ^m → (ρ + 1)²/(3ρ² − 1)`; the
error ratio `(ρ − λ_{m+1})/(ρ − λ_m)` tends to `ρ⁻¹`.

The compared surface uses two definitions made here, each a few lines and
spelled in Mathlib terms: `coxE m` (the `E_m` polynomial above) and
`lambdaE m` (the supremum of its real roots `> 1`). Statement (6) proves what
they are meant to be: for `m ≥ 10`, `lambdaE m` is a root of `coxE m`, the only
real one `> 1`, and a Salem number in `(1, ρ)`.
-/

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

/-! ### Version 2: the dichotomy, and the rate of approach

Statements (4)–(6). The two definitions below (`coxE`, `lambdaE`) are the only ones on the
compared surface; each is spelled in Mathlib vocabulary. In (6), `rho` is a real number with
`rho ^ 3 = rho + 1`: the plastic number `ρ = 1.3247…`, the smallest Pisot number
(Siegel 1944). -/

/-- **(4) The reciprocal / Pisot dichotomy in degree `≥ 3`** (classical; Smyth 2015, Lemma 1,
after Salem 1963, p. 26; Hironaka 2006, §3.3; McKee–Smyth 2012, Lemma 6.2): let `P ∈ ℤ[X]` be monic, irreducible over
`ℚ`, of degree `≥ 3`, with a real root `λ > 1` and every other complex root in the closed
unit disk. Then (i) `P` is reciprocal (`P.reverse = ±P`) iff `P` has a root on the unit
circle, and (ii) `P` is non-reciprocal iff every other root lies strictly inside the circle
(`λ` is a Pisot number). The hypothesis `aeval λ P = 0` records the root pattern; the
argument does not consume it. (iii) The degree hypothesis is needed: `X² − 3X + 1` is
reciprocal, has the root `(3 + √5)/2 > 1` whose only conjugate `(3 − √5)/2` is its inverse
and lies in `(0, 1)`, and has no root on the unit circle. -/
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
      (∀ z : ℂ, z ^ 2 - 3 * z + 1 = 0 → ‖z‖ ≠ 1)) := by
  sorry

/-- **(5) Salem's construction with its rate.** Let `P` be a monic integer polynomial with
the Pisot pattern of (2) — one real root `α > 1`, every other complex root strictly inside
the unit circle, conjugation-closed — and the nondegeneracy `P(1/α) ≠ 0`. Write
`P* = P.reverse` (`z^p·P(1/z)`) and `P′ = P.derivative`. Then:
* `P′(α) > 0`;
* **the rate law**: for every real `c` and every sequence `λ_n → α` with
  `λ_nⁿ·P(λ_n) + c·P*(λ_n) = 0` for all large `n`, `(α − λ_n)·αⁿ → c·P*(α)/P′(α)`, i.e.
  `α − λ_n ~ (c·P*(α)/P′(α))·α^(−n)`: the coefficient carries the construction's own sign `c`
  (not `−c`), and the limit has the sign of `c·P(1/α)`;
* **the two ladders**: with `e = ±1` the sign of `P(1/α)` (so that `e·P*(α) > 0`), there
  are `N ≥ 2` and sequences `λ⁻, λ⁺` such that for every `n ≥ N`, `λ⁻_n` is a Salem number,
  a root of `XⁿP + e·P*`, below `α`, with `λ⁻_n < λ⁻_{n+1}`, and `λ⁺_n` is a Salem number,
  a root of `XⁿP − e·P*`, above `α`, with `λ⁺_{n+1} < λ⁺_n`; both tend to `α`; and
  `(α − λ⁻_n)·αⁿ → e·P*(α)/P′(α) > 0`, `(α − λ⁺_n)·αⁿ → −e·P*(α)/P′(α) < 0`.
The underlying identity is Hironaka 2006, proof of Thm 13, p. 507 (exact as printed for
`tⁿP − P*`, `c = −1`; for `tⁿP + P*` her right side takes a factor `−1`). -/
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
            / (P.derivative.map (Int.castRingHom ℝ)).eval alpha)) := by
  sorry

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

/-- **(6) The rate at the plastic number** — the instance of (5) at `P = X³ − X − 1`,
`c = −1`. For every `m ≥ 10`, `λ_m` is a root of the `E_m` polynomial `coxE m`, lies below
`ρ`, is the only real root of `coxE m` greater than `1`, and is a Salem number — a real
algebraic integer `λ_m > 1`, all other conjugates in the closed unit disk, at least one on
the unit circle, `1/λ_m` among them. The Salem numbers `λ_m` approach `ρ` with the explicit
constant `(ρ − λ_m)·ρ^m → (ρ + 1)²/(3ρ² − 1) = 1.2672400139…`, i.e.
`ρ − λ_m ~ ((ρ + 1)²/(3ρ² − 1))·ρ^(−m)`; and the error ratio tends to `ρ⁻¹`:
`(ρ − λ_{m+1})/(ρ − λ_m) → ρ⁻¹ = 0.7548776662…` (each rung shrinks the error by the factor
`1/ρ`). -/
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
  sorry

end SalemTheorem
