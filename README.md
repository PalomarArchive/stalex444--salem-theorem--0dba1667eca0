# Salem's theorem: every Pisot number is a two-sided limit of Salem numbers, with the rate of approach

Kernel-checked, in Lean 4 + Mathlib: **Salem's theorem** — every Pisot
number is a limit point of Salem numbers from both sides — with both of
Salem's constructions, and, new in version 2, the **rate** at which the
Salem numbers of Salem's construction approach the Pisot number, with an
explicit leading coefficient. The theorem is Theorem IV, Chapter III,
p. 30 of R. Salem, *Algebraic Numbers and Fourier Analysis* (D. C. Heath,
Boston, 1963): "Every number of the class S is a limit point of numbers
of the class T on both sides." Here S is the class of Pisot numbers —
real algebraic integers `α > 1` all of whose other conjugates lie
strictly inside the unit circle — and T the class of Salem numbers —
real algebraic integers `τ > 1` all of whose other conjugates lie in the
closed unit disk, at least one on the unit circle.

Version 2 keeps the three compared statements of version 1 textually
unchanged and adds three: (4) the classical reciprocal/Pisot dichotomy
that version 1 cited; (5) Salem's construction with its rate, for every
pattern polynomial; and (6) the instance of (5) at the smallest Pisot
number `ρ = 1.3247…` (the real root of `x³ − x − 1`), the `E_m` Coxeter
family, with the explicit constant.

## Research interest

**The question.** Salem's construction (Case 1) produces, from a Pisot
number `α` with minimal-type polynomial `P` and `P* = z^p·P(1/z)`, roots
`λ_n` of `XⁿP ± P*` that are Salem numbers and tend to `α` from both
sides. How fast, and with what constant?

**The answer, in general (statement (5)).** For every sequence of roots
`λ_n → α` of `XⁿP + c·P*`,

    (α − λ_n)·αⁿ  →  c·P*(α)/P′(α),

with the construction's own sign `c` in the coefficient (the limit has the
sign of `c·P(1/α)`): the ladder below `α` (`c = e`, the
sign of `P(1/α)`) has `α − λ⁻_n ~ (e·P*(α)/P′(α))·α^(−n)` with a positive
coefficient, and the ladder above has `λ⁺_n − α ~ (e·P*(α)/P′(α))·α^(−n)`.
Statement (5) also exhibits both ladders, for all `n ≥ N`, as monotone
sequences of Salem numbers — Boyd's "for all sufficiently large m",
stated here for Case 1. This is a reusable root-perturbation theorem
with an explicit leading coefficient (the kernel lemma `rate_of_roots`:
for real `P`, `Q`, a simple root `α > 1` of `P`, and `λ_n → α` with
`λ_nⁿP(λ_n) + Q(λ_n) = 0` eventually, `(α − λ_n)αⁿ → Q(α)/P′(α)`).

**The instance (statement (6)).** At `ρ`, the minus construction with
`P = X³ − X − 1` is, up to the factor `X − 1`, the sequence of Coxeter
polynomials of the `E_m` diagrams:
`X^(m−2)(X³ − X − 1) + (X³ + X² − 1) = (X − 1)·E_m(X)`
(Gross–Hironaka–McMullen 2009, Cor. 4.3). For `m ≥ 10` its only real
root `λ_m > 1` is a Salem number (`λ_10` is Lehmer's number), the roots
increase to `ρ` (McMullen 2002, Thm 7.4: "from below"), and

    (ρ − λ_m)·ρ^m  →  (ρ + 1)²/(3ρ² − 1) = ρ⁶/(3ρ² − 1) = 1.2672400139…,

so `ρ − λ_m ~ 1.26724·ρ^(−m)`, and the error ratio
`(ρ − λ_{m+1})/(ρ − λ_m)` tends to `ρ⁻¹ = 0.7548776662…` (each rung
shrinks the error by the factor `1/ρ`).

**Credit.** The ingredients are in print, and this entry claims no
priority.
- Salem 1963, pp. 30–31 (inspected as page images by an outside
  prior-art audit, 2026-11-27): the construction and the two-sided
  limit, proved with a shrinking bracket; no rate coefficient.
- Boyd–Mossinghoff, 'Small limit points of Mahler's measure',
  Experiment. Math. 14 (2005), p. 412: for the Salem–Boyd family
  `y f(x) + f*(x)` they state geometric convergence, with base set by
  the exterior root of `f`, and specialize to `f = x³ − x − 1` (the
  branch from above) with a leading-term asymptotic
  `|θ_n − θ_0| ~ 1/(|f′(θ_0)|·θ_0^n)` (as retrieved; the page was not
  inspected as an image). For that family the coefficient is
  `|f*(θ_0)|/f′(θ_0) = ρ⁴/(3ρ² − 1)`, which at the matched index is the
  constant of (6); the retrieved display lacks the factor `ρ⁴`, either a
  misprint or an extraction loss, not resolved here.
- E. Hironaka, "Salem–Boyd sequences and Hopf plumbing", Osaka J. Math.
  43 (2006), proof of Theorem 13, p. 507: for `tⁿP(t) ± P*(t)`, the
  identity `α^(n) − α = (α^(n))^(−n)·P*(α^(n))/(P_1(α^(n))·∏(α^(n) − α_j))`,
  used there for the argument of `α^(n) − α`. As printed (with no
  construction sign) it is exact for `tⁿP − P*`; for `tⁿP + P*` its right
  side takes a factor `−1`. Her text defines `P_1` as the largest monic
  integer factor of `P` with no roots outside the circle, which for an
  irreducible `P` with one large root is `1`; the identity holds with
  `P_1` read as the full cofactor `P/(X − α)`. The kernel lemma behind
  (5) is her identity in that reading (for the `E_m` case, the cofactor
  `P/(X − ρ) = X² + ρX + ρ² − 1`). The passage to the limit needs an
  a-priori bound `λ_n ≥ a > 1`, which gives `n(α − λ_n) → 0` and hence
  `(α/λ_n)ⁿ → 1`; no proof of this step was located in the sources
  opened (Boyd–Mossinghoff 2005 state the resulting asymptotic at
  `x³ − x − 1`); the kernel proves it (`rate_core`).
- Gross–Hironaka–McMullen, J. Number Theory 129 (2009), Cor. 4.3: the
  `E_m` polynomial identity. McMullen, Publ. Math. IHÉS 95 (2002),
  Thm 7.4: the `E_m` limit from below.
- A preprint dated 7 November 2026 (Myo Oo, with AI systems listed as
  coauthors, "On Lehmer's Conjecture and the E10 Lattice…", Theorem 2.1)
  advertises an asymptotic for the same family; its tabulated values
  agree with the constant of (6) under the index shift `m = N − 2`, but
  its displayed equation
  could not be verified in the accessible text. It is recorded as a
  same-family lead.

**What this entry adds.** The kernel-checked theorem: the rate (5)
along both of Salem's ladders for every pattern polynomial, with Boyd's
'for all sufficiently large m' (which version 1 did not state), and its
`E_m` instance (6). The closed constant `(ρ + 1)²/(3ρ² − 1)` was not
located as a displayed formula in the classical sources checked (Salem
1963; Boyd 1978 §§4–5; Hironaka 2002, 2006, 2007; Hironaka–Kin 2006;
McMullen 2002; Gross–Hironaka–McMullen 2009; McKee–Rowlinson–Smyth 1999;
McKee–Smyth 2005, 2010; Smyth 2008, 2015; Evripidou 2015;
Brunotte–Thuswaldner 2015). It is, however, the correct coefficient of
the asymptotic Boyd–Mossinghoff display for the companion branch, and
the Oo preprint tabulates values consistent with it. Its priority is
therefore not claimed in either direction.

**Context for (4).** Statement (4) is the classical dichotomy behind
Salem's definition of the class T (Smyth 2015, Lemma 1, after Salem
1963, p. 26; Hironaka 2006, §3.3). Take an irreducible monic integer
polynomial of degree `≥ 3` with one real root `λ > 1` and every other
root in the closed unit disk. A root on the unit circle occurs iff the
polynomial is reciprocal, and otherwise `λ` is a Pisot number. The first
half is the reciprocity behind the clause "`1/τ` is a conjugate", which
version 1 wrote into the Salem-number spelling and cited without
formalizing (fidelity (c)); the transfer to that spelling is still not
formalized. The second half is the fact that a Pisot polynomial of
degree `≥ 3` is not reciprocal (McKee–Smyth 2012, Lemma 6.2; held in
version 1 as the supporting `reciprocal_quadratic_of_inv_root` and in
PALOMAR-2026-11-20-000002). It is why Case 1's proviso can fail only in
degree 2, where Case 2 takes over; the reciprocal Pisot quadratics
`x² − ax + 1`, `a ≥ 3`, show that the degree hypothesis is needed, and
`X² − 3X + 1`, the smallest, is the third conjunct of (4).

**Audience.** Formalized number theory (reciprocal polynomials,
conjugate locations, asymptotics of roots, with `minpoly`, `IsIntegral`,
`Polynomial.reverse`, `Polynomial.derivative`, `Filter.Tendsto` and
`sSup` on concrete objects); Mahler measure and Salem/Pisot arithmetic
(an exact, reusable control of the canonical accumulating Salem
sequences); Coxeter spectral theory (the `E_m` spectral radii, starting
at Lehmer's number, and their quantitative approach to `ρ`).

## The six compared statements

Version 1 (unchanged):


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
in statements (1)–(3).

Version 2:

- `pisot_salem_dichotomy` — **the reciprocal/Pisot dichotomy in
  degree `≥ 3`** (classical; above). Let `P ∈ ℤ[X]` be monic,
  irreducible over `ℚ`, of degree `≥ 3`, with a real root `λ > 1` and
  every other complex root in `‖z‖ ≤ 1`. Then `P` is reciprocal
  (`P.reverse = ±P`) iff it has a root on the unit circle, and
  non-reciprocal iff every other root lies strictly inside, i.e. `λ` is
  a Pisot number. The degree hypothesis cannot be dropped:
  `X² − 3X + 1` is reciprocal, with root `(3 + √5)/2 > 1` and no root on
  the circle (third conjunct).
- `salem_rate` — **Salem's construction with its rate.** Under the
  hypotheses of (2), with `P* = P.reverse`, `P′ = P.derivative` and
  `e = ±1` the sign of `P(1/α)`: `P′(α) > 0`; for every real `c` and
  every sequence `λ_n → α` with `λ_nⁿ·P(λ_n) + c·P*(λ_n) = 0` for all
  large `n`, `(α − λ_n)·αⁿ → c·P*(α)/P′(α)`; and there are `N ≥ 2` and
  sequences `λ⁻`, `λ⁺` such that for every `n ≥ N`, `λ⁻_n` is a Salem
  number, a root of `XⁿP + e·P*`, below `α`, with `λ⁻_n < λ⁻_{n+1}`, and
  `λ⁺_n` is a Salem number, a root of `XⁿP − e·P*`, above `α`, with
  `λ⁺_{n+1} < λ⁺_n`; both tend to `α`, with
  `(α − λ⁻_n)·αⁿ → e·P*(α)/P′(α)` (positive: `e·P*(α) > 0` is a
  conjunct) and `(α − λ⁺_n)·αⁿ → −e·P*(α)/P′(α)`.
- `rate_law` — **the rate at the plastic number.** With
  `coxE m = X^(m−2)(X³ − X − 1) + (X³ + X² − 1)` and `lambdaE m` the
  supremum of its real roots `> 1`: for every `m ≥ 10`, `lambdaE m` is a
  root of `coxE m`, lies below `ρ`, is the only real root of `coxE m`
  greater than `1`, and is a Salem number (the same inline spelling as in
  (1)–(3)); `(ρ − λ_m)·ρ^m → (ρ + 1)²/(3ρ² − 1)`; and
  `(ρ − λ_{m+1})/(ρ − λ_m) → ρ⁻¹`.

The two definitions on the compared surface (`coxE`, `lambdaE`) are made
in `Challenge.lean` in Mathlib vocabulary and repeated verbatim in
`Solution.lean`; statement (6) proves that, for `m ≥ 10`, `lambdaE m` is
the unique real root `> 1` of `coxE m`, and a Salem number in `(1, ρ)`.
Statements (1)–(5) use no definition made here.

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

### Statements (4)–(6)

`SalemReciprocal` proves the dichotomy through `P(z) = 0 ⇒
P.reverse(1/z) = 0`: a circle root `z` gives the common root `z̄ = 1/z`
of `P` and `P.reverse`, so irreducibility forces `P.reverse = ±P`.
Conversely, if a reciprocal `P` had no root on the circle, its roots
(closed under `z ↦ 1/z`, every root other than `λ` strictly inside)
would all lie in `{λ, 1/λ}`, and separability of the irreducible `P`
would force degree `≤ 2`.

`SalemRate` proves the rate. `rate_core`: if `P = (X − α)·G` with
`G(α) ≠ 0` and `λ_nⁿP(λ_n) + Q(λ_n) = 0`, then
`(α − λ_n)·λ_nⁿ·G(λ_n) = Q(λ_n)`; eventually `λ_n > a = (1 + α)/2`, so
`|α − λ_n| ≤ K·a^(−n)`, hence `n|α − λ_n| → 0`, hence
`n·log(α/λ_n) → 0` (from `|log(α/λ)| ≤ |α − λ|` for `λ ≥ 1`), hence
`(α/λ_n)ⁿ → 1`, and `(α − λ_n)·αⁿ = (α/λ_n)ⁿ·Q(λ_n)/G(λ_n) → Q(α)/G(α)`.
`rate_of_roots` is the same with `G(α) = P′(α)`. `two_ladders` runs
version 1's below-ladder (`PdtPisotLadder.pisot_ladder_family`) and
above-ladder (`PdtSalemEndgame.pisot_ladder_above`) with the finiteness
discharge and the certificates for every `n ≥ N`, and attaches the rate
to each; `salem_rate` routes the sign of `P*(α) = α^p·P(1/α)` exactly as
version 1's `salem_construction_two_sided` does. For (6), `mu_rate` calls
`salem_rate` at `P = X³ − X − 1` (`P.reverse = −(X³ + X² − 1)`,
`cubic_reverse`) with `c = −1` along `λ_{n+2}`, which gives
`(ρ − λ_m)·ρ^(m−2) → (ρ³ + ρ² − 1)/(3ρ² − 1) = (ρ² + ρ)/(3ρ² − 1)`;
multiplying by `ρ²` gives the constant, and the error ratio is the
quotient of two shifts of that limit. Uniqueness of the root `> 1`
(`chi_root_unique`) is version 1's minus-family trichotomy (every root
of `X^nP − P*` is unimodular, `λ`, or `1/λ`). The Salem property of
`λ_m` (`mu_isSalem`) is version 1's minus-family certificate at the
plastic pattern data of `PdtSalemPlasticPattern`, with the integer
degeneracies excluded directly (`λ_m ∈ (1, 2)`, `λ_m + 1/λ_m ∈ (2, 3)`).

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

Version 2 adds the rate. The mechanism is Hironaka's identity (above),
and geometric convergence at the plastic number is in Boyd–Mossinghoff
2005. The `E_m` ladder and its limit are McMullen 2002, Thm 7.4, and
Gross–Hironaka–McMullen 2009. The minimality of `ρ` among Pisot
numbers is Siegel, Duke Math. J. 11 (1944), 597–602. Onset and
monotonicity of Salem–Boyd sequences are Boyd 1977, pp. 320–321, as
given by Hironaka 2006, Prop. 15 (for `E_m`, the onset is `m ≥ 10`);
statement (5) does not make its index `N` explicit.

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

Version 2: Mathlib at the pin `0653561` still contains no Pisot or
Salem numbers. The related registered entry PALOMAR-2026-11-20-000002
(Smyth's theorem, stalex444/smyth-mahler-bound-rho: `M(P) ≥ ρ` for every
non-reciprocal integer polynomial with nonzero constant term) shares no
code with this one. No prover-ecosystem sweep for a prior formalization
of a convergence rate in Salem's construction was re-run for version 2
beyond Mathlib at the pin.

## Version history

- **Version 1** — commit `887be76`, Lean 4.31.0 / Mathlib `fabf563a`,
  three compared statements; registered 2026-09-02 as
  PALOMAR-2026-09-02-000003.
- **Version 2** — this revision, Lean `v4.35.0-rc2` / Mathlib
  `065356127b1d`, six compared statements. Statements (1)–(3) and
  their docstrings are byte-identical to version 1. The seven version-1
  Lean modules (`PdtPisotLadder`, `PdtSalemCircle`, `PdtSalemArith`,
  `PdtSalemMinus`, `PdtSalemEndgame`, `PdtSalemQuadUnit`, `SalemPisot`)
  differ from `887be76` only by the module-system header (`module` /
  `public import` / `@[expose] public section`) that the registry now
  requires; their docstrings are unchanged. The toolchain forced no
  proof repair in them. New: statements (4)–(6) and the modules below.

## Layout and build

`Challenge.lean` (imports Mathlib only) states the six results with
placeholder proofs and the two definitions; `Solution.lean` proves
them all by transfer. Proof modules:

- from version 1, header-only changes: `PdtPisotLadder`,
  `PdtSalemCircle`, `PdtSalemArith`, `PdtSalemMinus`,
  `PdtSalemEndgame`, `PdtSalemQuadUnit`, and the bridge `SalemPisot`;
- carried from the registered entry PALOMAR-2026-09-01-000005
  (stalex444/mahler-minimizer-compositum; the three files are unchanged
  there from version 2, `84b364a`, to version 3, `ab5420b`):
  `PdtSalemFamily` (the `E_m` ladder roots `μ_k` as `sSup` of a compact
  root set, their monotonicity and limit `ρ`), `PdtPisotBoundary` (the
  non-real roots of `x³ − x − 1` lie inside the unit circle) and
  `PdtSalemPlasticPattern` (the plastic pattern data). Their retained
  declarations are identical to that entry's, with module docstrings
  edited, two unused parts removed (a section of `PdtSalemFamily` on a
  polynomial not used here, and the corresponding half of
  `PdtPisotBoundary`, `quartic_conj_norm_gt_one` and
  `pisot_boundary_dichotomy`), and one lemma of
  `PdtSalemPlasticPattern` renamed (`Qmap_of_reflect`). This package's
  `PdtSalemMinus` is version 1's file (that entry revised its own copy
  in its version 3);
- new in version 2: `SalemReciprocal` (statement (4); ported from the
  author's development) and `SalemRate` (the root-perturbation theorem,
  the two ladders, statement (5), and the `E_m` lemmas used by (6)).

Three proof lines in `SalemReciprocal` were repaired for the
toolchain: Mathlib now builds `Polynomial.revAt` from `revAtFun`, so
coefficient computations use `revAt_le` / `revAt_eq_self_of_lt` in
place of unfolding `revAt`, in `quadratic_caveat` (part of compared
statement (4)); no statement changed.

`comparator.json` is the machine comparison surface;
`formalization.yaml` carries sources, classification, and disclosure;
`BUILD.txt` is the build and axiom record.

```
lake exe cache get
lake build
```

(pinned toolchain `leanprover/lean4:v4.35.0-rc2` and Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`; a green build is the kernel
verification. The six `sorry` warnings in `Challenge.lean` are the
comparison placeholders. `Solution` prints one axiom audit per compared
theorem, each exactly `propext`, `Classical.choice`, `Quot.sound`.)

## Provenance

This repository is the complete, self-contained development for this
entry: the proof modules build here with the pinned toolchain and import
nothing outside Mathlib and each other. The `Pdt` file prefix and the
`PDT` namespace are the naming conventions of the version-1 modules and
of the carried modules, kept so that their declarations are unchanged;
the new modules use the namespace `SalemRate`. No module outside this
repository is imported, and no result here depends on anything outside
it.
