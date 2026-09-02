# Salem's theorem: every Pisot number is a two-sided limit of Salem numbers

Kernel-checked, in Lean 4 + Mathlib: **Salem's theorem** — every Pisot
number is a limit point of Salem numbers from both sides — with both of
Salem's constructions. The theorem is Theorem IV, Chapter III, p. 30 of
R. Salem, *Algebraic Numbers and Fourier Analysis* (D. C. Heath, Boston,
1963): "Every number of the class S is a limit point of numbers of the
class T on both sides." Here S is the class of Pisot numbers — real
algebraic integers `α > 1` all of whose other conjugates lie strictly
inside the unit circle — and T the class of Salem numbers — real
algebraic integers `τ > 1` all of whose other conjugates lie in the
closed unit disk, at least one on the unit circle.

## The three compared statements

- `salem_theorem` — **Salem's theorem for Pisot numbers.** For a real
  algebraic integer `α > 1` every other complex root of whose minimal
  polynomial has modulus `< 1`, and every `ε > 0`, there is a Salem
  number in `(α − ε, α)` and one in `(α, α + ε)`. The Pisot hypothesis
  is spelled `1 < α`, `IsIntegral ℤ α`,
  `∀ z ∈ (minpoly ℚ α).aroots ℂ, z ≠ α → ‖z‖ < 1`.
- `salem_construction_two_sided` — **the main construction, with its
  family root** (Salem 1963, p. 30, Case 1; Boyd 1978, p. 1252,
  eq. (26)). For a monic integer polynomial `P` with the Pisot pattern
  — complex factorization `(X − α)·∏(X − z)` with `α > 1` real and every
  `z` strictly inside the unit circle, conjugation-closed — and the
  nondegeneracy `P(1/α) ≠ 0` (a proviso that on the pattern domain is strictly STRONGER than Boyd's — coinciding, when P is the minimal polynomial, with Boyd's
  "provided P is not a reciprocal quadratic" and with the reason clause of Salem's, "so that Q and P will not be identical"; Salem's stated
  hypothesis, "θ not a quadratic unit", is stronger), there is a sign
  `e = ±1` — the sign of `P(1/α)` — such that for every `ε > 0` some
  `X^m·P + e·P.reverse` with `m ≥ 2` has a Salem root in `(α − ε, α)`
  and some `X^m·P − e·P.reverse` with `m ≥ 2` has a Salem root in
  `(α, α + ε)`; `P.reverse` is `z^p·P(1/z)`, `p = deg P`. The
  nondegeneracy is load-bearing (it is the existence of the sign), and
  Boyd's "for all sufficiently large m" is not stated: the statement
  asserts, per `ε`, some index `m`.
- `salem_quadratic_unit` — **the excluded case, with its family root**
  (Salem 1963, p. 31, Case 2). For every reciprocal quadratic Pisot
  unit `α² = rα − 1`, `r ≥ 3`, and every `ε > 0`, some
  `(X² − rX + 1)(X^{2m} + 1) + X^{m+1}` with `m ≥ 1` has a Salem root
  in `(α − ε, α)` and some `(X² − rX + 1)(X^{2m} + 1) − X^{m+1}` with
  `m ≥ 1` has a Salem root in `(α, α + ε)` — Salem's Chebyshev family
  `(x − r)·T_m(x) ∓ 1`, `x = y + 1/y`, in pulled-back polynomial form.

Statement (1) is the theorem; (2) and (3) each carry their
construction, and neither follows from (1), since their conclusions
name a root of a specific polynomial.

A Salem number is spelled by Salem's definition of the class T (1963,
p. 26) with the clause that `1/τ` is a conjugate stated explicitly —
classically a consequence (Salem 1963, p. 26; Smyth 2015, Lemma 1),
here part of the conclusion; the equivalence with the reciprocal
degree-≥-4 definition is not formalized. No custom definitions appear
in the compared statements.

## How the theorem is assembled (supporting, not compared)

The proof modules prove a **pattern-form** theorem, `salem_theorem_full`
(`PdtSalemQuadUnit`): for any monic integer polynomial with the Pisot
pattern, Salem numbers approach `α` from both sides, with no
nondegeneracy hypothesis. It is stated over pattern polynomials rather
than Pisot numbers — a larger index set (`X^k` times a minimal
polynomial has the pattern) but equivalent in content, since the large
root of any pattern polynomial is itself a Pisot number — and the
compared `salem_theorem` is the classical Pisot-number form transported
from it through the bridge `SalemPisot.pattern_of_pisot`: the minimal
polynomial over `ℤ` of a Pisot number carries the pattern data (the Gauss
step `minpoly ℚ α = (minpoly ℤ α).map ℚ`, ℤ being integrally closed;
separability of the irreducible minimal polynomial in characteristic
zero; conjugation-invariance of integer coefficients). The pattern-form
theorem splits on `P(1/α) = 0`: the nonzero branch is the assembly
`PdtSalemEndgame.salem_two_sided`; the zero branch reduces to
`PdtSalemQuadUnit.salem_two_sided_quad_unit` through the supporting
lemma `reciprocal_quadratic_of_inv_root` — a pattern polynomial
vanishing at `1/α` forces `α² = rα − 1`, `r ≥ 3` (the elementary
"reciprocal Pisot ⇒ quadratic", McKee–Smyth 2012, Lemma 6.2). Those two
assemblies conclude with a Salem number in each window and discard the
index and the family polynomial; compared statements (2) and (3) are
the same assemblies re-run in `SalemPisot`
(`SalemPisot.salem_construction_two_sided`,
`SalemPisot.salem_quadratic_unit`) with the index `m` and the root
equation kept in the conclusion. The book runs Case 1 under the proviso
and handles the quadratic units in Case 2; the kernel unifies both
cases in a single statement — a presentational unification of Salem's
own two cases, not a strengthening of the theorem, which has no gap.

Underneath: the circle counts — `m + p − 2` unimodular roots of the plus
family `z^m·P + z^p·P(1/z)` (`p = deg P`), `m + p − 3` interior circle
roots plus `z = 1` for the minus family, `2m` for the quadratic-unit
family — are intermediate-value arguments on explicit real phases, with
no argument principle and no Rouché; the trichotomy (every root
unimodular or in `{τ, 1/τ}`, under the side hypotheses `1 ≤ m` and
`3 ≤ m + p`) is a multiset squeeze against the degree; Salem-ness is an
arithmetic certificate (the minimal polynomial divides the family; the
Gauss step excludes degrees 1 and 2 and forces `1/τ` a conjugate), with
the two integer degeneracies `τ ∈ ℤ`, `τ + 1/τ ∈ ℤ` discharged by
finiteness along the ladders, or directly for the quadratic-unit family.

## The classical story

Pisot numbers were isolated by Pisot (Ann. Sc. Norm. Sup. Pisa 7 (1938),
205–248) and, independently, by Vijayaraghavan (J. London Math. Soc. 15
(1940); Proc. Cambridge Philos. Soc. 37 (1941); J. London Math. Soc. 17
(1942)); Salem proved the set S closed (Duke Math. J. 11 (1944),
103–108, Vijayaraghavan's conjecture). Salem numbers were defined and
first studied in Salem's 1945 paper (Duke Math. J. 12, 153–172; §6 for
the definition, per Smyth 2015), where the construction
`z^m·P(z) ± z^p·P(1/z)` (Boyd writes `k` for the degree `p`) and the
two-sided limit originate — the result printed as Theorem IV in the
1963 monograph (pp. 30–31; the definition of T on p. 26). Boyd
(Math. Comp. 32 (1978), p. 1252, eq. (26)) states the construction with
the proviso "provided P is not a reciprocal quadratic"; Boyd (Duke Math.
J. 44 (1977)) proved the converse — every Salem number arises from the
construction — which is **not** formalized here. Smyth's survey
"Seventy years of Salem numbers" (Bull. London Math. Soc. 47 (2015),
§3.1) places the theorem and notes the degree-2 exception; the textbook
home is Bertin, Decomps-Guilloux, Grandet-Hugot, Pathiaux-Delefosse,
Schreiber, *Pisot and Salem Numbers* (Birkhäuser, 1992), Chapter 6.

## Prior formalizations (as of 2026-09-01)

Per the 2026-09-01 sweep — Mathlib at the pinned revision and at master,
Loogle, the Isabelle AFP (title/abstract/filename level), Coq, HOL Light,
Metamath, and arXiv; GitHub native code search and Mizar were not run —
this repository is not aware of a prior formalization of Salem's theorem
or of Salem numbers in any surveyed prover ecosystem. Adjacent prior
art: google-deepmind/formal-conjectures defines `IsPisot` (with the
golden-ratio instance; no Salem numbers, no Salem theorem); the compared
`salem_theorem` adopts that spelling of the Pisot hypothesis, inlined.
Mathlib supplies the minimal-polynomial, separability, splitting, and
`Complex.arg` infrastructure and contains no Pisot or Salem theory at
the pin.

## Layout and build

`Challenge.lean` (imports Mathlib only) states the three results with
placeholder proofs; `Solution.lean` proves them by transfer from the
bridge module `SalemPisot` (the Pisot-number bridge, `salem_theorem`,
and the two assemblies re-run with their family roots kept), which
rests on the six proof modules — `PdtPisotLadder` (the below-ladder),
`PdtSalemCircle` (the circle count and the trichotomy), `PdtSalemArith`
(the arithmetic certificate), `PdtSalemMinus` (the minus family),
`PdtSalemEndgame` (the above-ladder, the finiteness discharge, and the
assembly `salem_two_sided`), and `PdtSalemQuadUnit` (the quadratic-unit
family, the reduction lemma, and `salem_theorem_full`);
`comparator.json` is the machine comparison surface;
`formalization.yaml` carries sources, classification, and disclosure.

```
lake exe cache get
lake build
```

(pinned toolchain and Mathlib; a green build is the kernel verification
— the three placeholder `sorry` warnings in `Challenge.lean` are the
only expected warnings; the build additionally prints three axiom
audits in `Solution`, one per compared theorem, each exactly `propext`,
`Classical.choice`, `Quot.sound`.)

## Provenance

This repository is the complete, self-contained development for this
entry: the proof modules build here with the pinned toolchain and import
nothing outside Mathlib and each other. The `Pdt` file prefix and the
`PDT` namespace are the naming conventions of the author's larger Lean
development; no module outside this repository is imported, and no
result here depends on anything outside it.
