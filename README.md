# V236.20 / V237.3 / V238.2 partial — Global Fourier assembly and continuous Haar cube estimates

**Status: uncompiled proof candidates, not a certified Lemma 4.4 or full paper.**

This batch adds 30 theorem candidates across the existing chart and manuscript-target modules. See the latest development section below and `V23618_REPORT.json`. Historical sections are preserved.

# V236.13 — Double periodization, finite-horizon chart derivatives and torus descent

**Status: uncompiled analytical proof candidates. Lemma 4.4 and the full paper are not certified.**

This revision extends V236.11 with 13 theorem candidates in the existing
`ExactPhaseSplitting.lean` module. The pinned Lean/Mathlib configuration is unchanged.

## V236.12–13 mathematical developments (Lemma 4.4, pp. 18–20)

- Balanced four-factor Leibniz estimate with bound `M*K*U*W*(4*A)^k` for
  the actual three-cutoff/phase amplitude. A separate quadratic jet bound
  absorbs `k!` into the finite-horizon rate `(N+1)*B`.
- Exact slow and horizontal periodicity of the double residue sum, and
  agreement with the original chart on its central support box when `2R<P1`.
- Joint continuity of each residue sum from a locally fixed finite sum;
  this yields joint continuity of the double extension.
- Descent of a continuous lattice-periodic real function to Mathlib's actual
  unit torus via the product open quotient map. The normalized chart has
  `Fin d ⊕ Fin d` coordinates, and the actual p.19 amplitude is instantiated
  using continuity and support of its original cutoffs.
- Exact pullback reconstruction from the actual torus Fourier coefficients
  **conditional on their absolute summability**. The slow-box agreement
  replaces the periodic extension by the original chart in this identity.

## Remaining obligations

The chart product bound still needs the affine-composition Gevrey estimates
for each cutoff, concrete phase-rate bounds on the relevant support, and
all-order coordinate derivative estimates for the double periodization.
Transfer these estimates to the descended torus, derive absolute summability
and the uniform quasipolynomial pooled tails, and integrate them with the
rational-frequency height and phase-splitting budgets. Only then can an exact
Lemma 4.4 theorem be claimed. V237–V245 remain open or partial.

## Reproduce

```bash
python3 scripts/verify_v226.py --bootstrap
python3 scripts/verify_v226.py --bootstrap --require-main
```

Local run without bootstrap: 15/15 static and finite-model stages passed;
4,274 new exact finite regression checks (153,227 cumulative in this run).
The pipeline exited 2 because Lean/Lake are unavailable. `V23613_REPORT.json`
records this run. No new candidate has been kernel checked. The quotient and
continuity API names were consulted in public Mathlib documentation, not
checked against the pinned revision. The main theorem gate remains unchanged.

---

# V236.11 — Local smooth residue periodization and pooled Fourier budgets

**Status: uncompiled proof candidates. Neither Lemma 4.4 nor the full paper is certified.**
Continues V236.9.2 without altering the pinned dependencies or the main theorem gate.

## Mathematical development (Lemma 4.4, pp. 18–20)

- Defines the actual bounded amplitude on p. 19, including the slow cutoff,
  original cutoff, equality selector, symmetric quadratic and slow-skew phases.
- Proves candidates for derivative support on open sets, a residue index box
  centered at `(u-a)/P`, its cardinality, and a fixed finite sum on a coordinate
  neighborhood. The latter justifies differentiation of the actual infinite sum.
- Links ordinary smoothness of individual summands to Mathlib's iterated
  derivatives, and identifies all coordinate derivatives of the residue sum.
- Transfers termwise envelopes to the periodized chain with a factor
  `(2*R/P+1)^d`, derives a coordinate Fourier coefficient bound by integration
  by parts, and accounts for collisions and finite pooling of envelopes.
- Adds 15 theorem candidates in the existing `ExactPhaseSplitting.lean` module;
  each is included in the requested axiom audit and V228 source inventory.

The smoothness of the particular composed cutoffs, global finite-horizon Gevrey
bounds for their product, smooth periodization of the slow variables and its
continuous torus descent are still open. The integrated Fourier estimate assumes
order-zero periodicity of the coordinate path and a bound on term derivatives;
these must be instantiated for the actual chart. The count and rational-height
bounds for all projection families remain to be integrated. No claims of an exact
full Lemma 4.4 proof or unconditional Theorem 1.1 are made.

## Reproduce

```bash
python3 scripts/verify_v226.py --bootstrap
python3 scripts/verify_v226.py --bootstrap --require-main
```

Local run: 14/14 static and finite-model stages passed; 2,460 new exact-arithmetic
checks (148,953 cumulative in this run). The pipeline exited 2 before kernel
verification because Lean/Lake are not installed. The newly used API names are
from public Mathlib documentation and have not been checked against the pin.
`V23611_REPORT.json` records the actual pipeline report. The main gate remains
intentionally unsatisfied; no placeholders or new custom axioms were added.

---

# V236.9.2 — Actual torus slicing and arbitrary-order Fourier tails

**Status: uncompiled Lean proof candidates; the full paper is NOT yet formalized.**
The complete V236.8.2 source and exact dependency pins have been preserved.

## Mathematical additions

Thirteen theorem candidates in `OpenAI086/Section04_QuadraticCharts/ExactPhaseSplitting.lean`:

- V236.9: actual cube coefficient formula, real-covering monomial identity,
  character splitting, measure-preserving coordinate Fubini, exact Fourier-rate
  norm, coefficient supremum bound, coordinate Fourier decay. The approach
  uses Mathlib's `UnitAddTorus.mFourierCoeff_eq_integral`,
  `volume_preserving_piFinSuccAbove`, `integral_prod_symm`, and
  `AddCircle.fourierCoeff_eq_intervalIntegral`, rather than a new assumption
  equating the two Fourier integrals.
- V236.9.1: sharp Leibniz bound `M*K*(2*A)^k` by exact binomial summation;
  product Haar integrability of a continuous amplitude; reconstruction from
  genuine coordinate derivative chains.
- V236.9.2: periodicity of a global differentiable chain; shell mass for arbitrary
  inverse-power order q; actual coefficient shell mass from coordinate
  derivative chains of order dimension + q. This is aimed at the arbitrary-J
  tail in Lemma 4.4, pp. 18–20. The max-coordinate shell convention is used.

The new results are linked in the V228 inventory and explicit axiom audit.
They do **not** construct the specific smooth chart periodization or its
quasipolynomial Gevrey envelope. The rest of Lemma 4.4, including pooled
height/frequency envelopes and chart identification, remains open.

## Reproduce

```bash
python3 scripts/verify_v226.py --bootstrap
```

For the additional strict main theorem gate:

```bash
python3 scripts/verify_v226.py --bootstrap --require-main
```

Both use `leanprover/lean4:v4.36.0-rc1` and the pinned Mathlib revision.
The second command is expected to fail until the unconditional theorem exists.
A build pass alone never marks the whole paper certified.

Local execution: 13/13 static/model stages passed; 1,714 new exact finite
regressions, 146,493 cumulative checks in this particular pipeline run.
The gate then exited 2 because Lean/Lake are absent and GitHub DNS resolution
is unavailable. No new declaration has been kernel checked, and compatibility
of the consulted Mathlib API names with the pinned revision is unconfirmed.
See `FULL_PAPER_STATUS.md` and `V23692_REPORT.json`.

---

# V236.8.2 — Coordinate product derivatives and Fourier slicing

**Status: uncompiled proof candidates.** The pinned toolchain and all existing
Lean modules are retained. V226 compilation is still blocked locally.

## Mathematical changes (Lemma 4.4, pp. 18–20)

- `v23681_quadratic_iterated` identifies the previous quadratic jet with
  Mathlib's actual iterated derivative; `v23681_quadratic_iterated_bound`
  transfers its factorial bound. `v23681_product_horizon` uses the complex
  Leibniz formula for real-coordinate slices, yielding M K (k+1)(2A)^k
  for two factors with derivative envelopes M A^i and K A^i.
- `v23682_fubini_coefficient` uses product-measure Fubini on an actual
  unit-interval Fourier integral with remaining measured parameters.
  `v23682_product_fourier_decay` combines the earlier coordinate IBP
  estimate with a unit-norm remaining carrier and probability measure.
  Product integrability, periodic derivative chains and their supremum
  bounds are explicit hypotheses. The torus Haar measure identification
  and actual chart derivative-chain construction are still open.
- `v23682_large_coordinate` constructs a coordinate of magnitude at least
  2^n in shell n+1. `v23682_torus_from_coordinate_decay` uses actual torus
  coefficients and derives reconstruction from decay in each nonzero
  coordinate, with order d+1 and envelope D=M0+2^(d+1) M. A global
  coefficient bound M0 handles the zero mode. The coordinate Fourier
  bound is still a premise of this reconstruction theorem; the product
  integral theorem is not yet connected to the actual torus coefficients.

## Verification

`python3 scripts/test_v23681_models.py`: 2,000 finite exact-rational
regressions passed (1,100 Leibniz, 300 Fourier polynomial slice,
600 coordinate-shell cases). These are not Lean proofs. The cumulative
`python3 scripts/verify_v226.py` passed all static/model stages, then
exited 2 because Lean and Lake are unavailable. The static audit finds
357 Lean modules, 2,049 theorem/lemma source tokens, no flagged placeholder
tokens, and all 59 catalog paths present. Seven new declarations have
requested-axiom audit entries. None has been kernel-checked here.

Open: full chart periodization smoothness, mixed-coordinate Gevrey bounds,
actual torus Haar/coordinate slice identification, exact infinite chart
separation and Lemma 4.6, the full Weyl alternative and inverse theorem,
and all remaining main-theorem dependencies. V236.9 is not complete.

Run `python3 scripts/verify_v226.py --bootstrap` on a network-enabled
machine. No new proof-completion or statement-equivalence certification
is claimed.

---

# V236.8 — Concrete dyadic lattice partition and all-order quadratic derivatives

**Status: uncompiled source candidates, not a formal proof of the manuscript.**
The previous V236.6 source is retained. No new Lean module or custom axiom
has been added. The actual pinned toolchain is unchanged. V226 remains the
mandatory first verification milestone.

## New mathematical candidates (Lemma 4.4, manuscript pp. 18–20)

All additions are in `OpenAI086/Section04_QuadraticCharts/ExactPhaseSplitting.lean`.

- V236.7: `v2367Radius`, `v2367ShellIndex`, `V2367Shell`, `v2367ShellEquiv`
  construct the full signed integer lattice partition using max-coordinate
  radius 1+max_j |v_j| and its natural-number base-two logarithm. The zero
  mode, including the zero-dimensional lattice, is included in shell zero.
  `v2367_shell_bounds`, `v2367_coordinate_bound`, `v2367_encode_injective`
  and `v2367_shell_card` give a finite box encoding and the bound
  `(2*2^(n+1)+1)^d <= (5*2^n)^d`. Max-coordinate radius is used instead of
  Euclidean radius; a dimension-dependent norm comparison is still needed
  for the manuscript's exact shell convention.
- `v2367_lattice_summable`, `v2367_torus_from_shells` remove the assumed
  shell-enumeration equivalence from the V236.4 summability and actual
  torus reconstruction interfaces. `v2367_concrete_shell_decay`,
  `v2367_torus_from_pointwise_decay` also discharge the shell counting
  premise: a coefficient bound D/(2^n)^(d+q) gives a shell mass at most
  5^d*D/(2^n)^q. The coefficient decay itself is not derived for the
  full periodized chart; the reconstruction corollary uses q=1.
- V236.8: `v2368Jet` gives the actual function-valued derivative chain for
  an affine logarithmic derivative L with L'=mu, via D_0=f, D_1=L*f,
  D_(n+2)=L*D_(n+1)+(n+1)*mu*D_n. `v2368_jet_derivative` uses
  the product rule and induction on pairs of consecutive derivatives;
  `v2368_jet_bound` derives ||D_n|| <= n! B^n when ||f||<=1, ||L||<=B,
  and ||mu||<=B^2. The two `v2368_quadratic_jet_*` declarations
  specialize this to the actual quadratic exponential, using the earlier
  analytic first derivative. This is a coordinate derivative estimate,
  not a proof of the full multidimensional Gevrey amplitude bound.

## Verification and remaining gaps

`python3 scripts/test_v2367_models.py`: 2,045 finite regression cases passed
(19 complete shells, 76 shell mass comparisons, 1,950 exact rational-complex
polynomial jet comparisons). These are model regressions, not Lean proofs.
The cumulative `python3 scripts/verify_v226.py` run passes all static and
model stages but exits 2 because Lean and Lake are unavailable locally.
The network also cannot resolve GitHub. The current repository contains
357 Lean modules, 2,042 theorem/lemma source tokens, 59 mapped manuscript
items, 18 individually classified items, and no flagged placeholder tokens.
All 12 new theorem declarations have explicit requested-axiom audit entries.
No new declaration has been kernel verified in this environment.

Open: full mixed-coordinate Gevrey product/periodization estimates,
multidimensional Fubini and integration-by-parts on actual chart coefficients,
exact infinite chart separation, Lemma 4.6 operator bound, full Lemma 4.3
geometry, and the remaining dependencies of the unconditional main theorem.
No statement-equivalence or proof-completion status is upgraded by this patch.

Use `python3 scripts/verify_v226.py --bootstrap` on a network-enabled machine
for the pinned Lean build and requested-axiom checks. Do not promote these
candidates to certified results until the kernel checks pass.

---

# V232 — Lemma 3.5 (uncompiled source candidates)

The rendered PDF p.13 states C(d+1)^4(log(2B)+log(2β/α)), with the
dimension factor multiplying both logarithms. Earlier errata claims about
this formula were based on flattened PDF text and are withdrawn. The
two-window counterexample remains valid for the hypothetical bound K+log₂(2β/α),
not for the actual paper. Historical declaration names remain for compatibility.
The existing sharper bounds and downstream packet applications are retained.
V232 adds the explicit supremum assembly, exact vector-tail characterization,
and scalar interval-cover formulation in the existing HeightBins module.
No kernel certification is claimed. The V226 compiler gate remains mandatory.

# V228 — manuscript-level statement targets (partial, uncompiled)

This cumulative patch does not certify V226 or V227. It introduces a single
new Lean module `OpenAI086/PaperTargets/ExactStatements.lean` containing:

* Lemma 2.1 vector-valued local norms and integral estimate target.
* Lemma 3.1 finite-generation packing target linked to the existing proof.
* Definition 4.1 rational chart matrix, unrestricted real frequencies,
  actual lattice sum, smooth amplitude and coordinate Gevrey bounds;
  a pointwise amplitude estimate candidate (not the full chart calculus).
* Lemma 8.5 arbitrary nested finite-set statement and harmonic bound target.
* Lemma 8.6 corrected finite chain statement with explicit endpoint inclusion.

The statement forms still need kernel elaboration and manuscript-equivalence
review, including coordinate partials vs. multi-index derivatives and the
reduction of real cardinality caps to natural ones. `V228Lemma85Goal`,
`V228HarmonicGoal`, `V228Lemma86CorrectedGoal` and `V228Lemma21VectorGoal` are
unproved obligations. The corrected 8.6 graph application remains open.

Run `python3 scripts/audit_v228_targets.py` for the 59-item static inventory
(`.verification/v228/target_inventory.json`). It labels model mappings and
records individually classified candidates without inferring proof completion.
Run `python3 scripts/verify_v226.py --bootstrap` for the cumulative verification
pipeline. No proof status is upgraded before Lean/Lake succeeds. V228 remains
partial; do not proceed to later certification milestones on a static pass.

# V227 — manuscript corrections (source candidates; V226 gate pending)

This cumulative patch preserves the pinned toolchain and existing modules.
It extends three existing Lean files, rather than introducing new modules.

- Lemma 3.5(2), pp. 13–14: retain the existing corrected actual rational-height
  scale count `v36_actual_qualifying_count`. The width cost is paid once per logarithmic packet. V232 PDF review
  confirms the original statement already includes the dimension factor. Added an explicit axiom audit request.
  The exact-arithmetic tests exercise actual coordinate evaluations and
  integer-scale windows; the source proof still needs elaboration.
- Lemma 5.3, pp. 32–33: the physical moment is sqrt(epsilon) times the
  difference of the private output coordinate and private input mean. The
  complex weighted increment estimate retains both contributions. Full
  conditional-expectation and delayed tensor-replacement estimates remain open.
- Lemma 8.6, pp. 67, 70: the final P subset C follows from the common frozen
  mode list, shift set and PRE/CURRENT thresholds in (22), by path inclusion
  and taking the primary image. New lemmas prove that implication for the
  actual derivative edge predicate. Identifying all P/C lists with those
  components in the chronological chain remains to be done.
- Section 9.1, p. 78: a role must pass at trials assigned to a later role,
  fail at trials assigned to itself, and pass at the final successful trial.
  The first-failure event has an exact role-wise factorization and unique
  assignment for arbitrary finite arity and trial count. The probabilistic
  and analytical applications are still separate obligations.

Run `python3 scripts/verify_v226.py --bootstrap` to execute source and model
checks, the actual pinned Lean build, and the selected-declaration axiom audit.
V226 has not been certified locally: Lean and Lake are absent. V227 is not
claimed complete. No new paper item or main theorem is certified by this patch.

---

# V226 — baseline verification (blocked, not certified)

Run `python3 scripts/verify_v226.py --bootstrap` on a network-enabled Linux
machine, or `python3 scripts/verify_v226.py` with the pinned toolchain installed.
The runner executes the static audit, V225 model regressions, existing pinned
build and requested-declaration axiom audit, stopping on the first failed stage.
It records a fresh report and logs in `.verification/v226/`. The first compiler
diagnostic is preserved when available. `baseline_verified` is set only after
both the build and requested-declaration audit succeed; it never certifies the
paper or the main theorem.

Local execution: static audit passed (356 modules, 59 mapped items); all 1300
V225 model checks passed; exit 2 because Lean/Lake are missing. GitHub DNS was
unavailable, so no elaboration repairs or new mathematical proofs are claimed.
Do not mark V226 or any later mathematical result verified until the baseline builds and the audit passes.
The existing Lean source and dependency pins remain unchanged.

---

# V225 — greedy fitting and actual chronological cutoff (source candidate)

Continuation of V220. This is not a completed paper formalization. No new
axioms are introduced. Lean kernel verification is blocked locally by the
missing Elan/Lean/Lake toolchain. Static and model tests are not certification.

## Changes

- `Section05_Adaptive/GreedyTermination.lean`: constructs the actual projection
  onto a finite selected set in a complex Hilbert space; proves nested energy,
  contraction, moment-triggered insertion gain, finite greedy termination and a
  local fit from a detection implication. This is a single-space argument; the
  private birth labels, simultaneous refits and inherited dyadic tree still need
  to be constructed from Lemma 4.12.
- `Section05_Adaptive/PairComparison.lean`: groups the terminal single-increment
  terms into four slots, proves staggered pair comparison and residual pair
  bounds for a complex bilinear form. Still requires analytic norm tests and
  uniform rates, plus the actual local bilinear form construction.
- `Section07_08_Sides/RollingEnergy.lean`: adds the actual complex-submodule
  rolling projection estimate using Mathlib orthogonal projections.
- `Section10_Completion/ChronologicalCutoff.lean`: constructs actual tuple and
  remainder costs via the chronological Bochner integrals and derives the
  triangular cutoff inequality. Constructs V219CutoffData from explicit
  integrability, leading-level cost, later tuple bounds and residual convergence.
  Does not prove the uniform analytic hypotheses or V219ExpansionInput.

## Checks and remaining gate

`python3 scripts/audit_source.py` and `python3 scripts/test_v225_models.py`
pass (1,300 exact-arithmetic model cases). `bash verify.sh build` reports
missing Elan. No Lean declaration is newly kernel-certified here.

Theorem1_1_Proved remains absent. The principal missing inputs are the full
Weyl and Fourier chart analysis, LSS inverse theorem, continuous inverse and
detection, inherited adaptive projections and predictors, curvature localization,
short-block side estimates, actual component geometry and full progression
counting application. The existing strict main theorem gate is unchanged.

---

# V220 partial source continuation of V215

Source-only changes; no Lean compiler or kernel checks were run. The version
label identifies the work on the roadmap, not completion of those milestones.

## New proofs and bridges (20 declarations)

- `Section05_Adaptive/ChronologicalExpansion.lean` (V216): exact chronological
  two-earliest-increment expansion, residual telescope, triangular tuple count,
  progression-coordinate identity and local Bochner integral identity under
  explicit integrability assumptions. Lemma 5.5's analytic pair-smallness,
  residual decay and actual adaptive fits are still open.
- `Section06_Localization/NearBandTransfer.lean` (V217): exact near/far split
  for equation (15), including terminal band, and the W/P near-band weight
  estimate. The coupled near-band analytic sum, graph localization and far-band
  cancellation are not proved by this coefficient estimate.
- `Section07_08_Sides/RollingEnergy.lean` (V218): rolling square budget for
  genuine nested orthogonal projections on an arbitrary real Hilbert space,
  with linear lag K and selected depth sets. It does not construct the side
  stacks, short-block comparison, or Section 8 component graph.
- `Section10_Completion/ActualAbsorptionBridge.lean` (V219–V220): exact real
  representation of the original local sum, uniform starting accuracy, limit
  passage on the finite tree, Proposition 2.3 and Theorem 1.1 implications from
  the explicit `V219ExpansionInput`. This input is NOT proved. It requires the
  actual Sections 5–10 decomposition and analytic estimates, and must not be
  installed as a global axiom. The existing strict main gate is unchanged.

## Remaining mathematical obligations

1. Compile and repair all source candidates, including V208 and subsequent
   candidates; no candidate can be certified from static checks.
2. Finish the Weyl Fourier-return argument, polar successive-minima
   transference, projector selection and all quantitative heights.
3. Complete Lemmas 4.4–4.6 (periodic Fourier inversion, Gevrey tails, exact
   separation) and establish the actual Leng–Sah–Sawhney inverse theorem or
   import a kernel-verified formal proof. The abstract V51 witness is not
   enough. Complete continuous cube convergence, Fejer approximation and
   detection.
4. Finish actual adaptive approximations, delayed predictor estimates, pair
   smallness, terminal residual decay, active collection and restart packing.
5. Complete curvature localization, color history, helper catalog closure,
   binary localization, coupled band transfer and short-block side estimates.
6. Construct actual linearized components, hereditary representatives,
   square energy and top counts. Complete the application of Lemma 9.1 to
   the actual frequency tests and the full group/amplitude/frequency budgets.
7. Discharge V219ExpansionInput using those constructions with uniform
   constants; only then use the V220 implication to prove the unconditional
   theorem at the existing strict verification gate.
8. Run full Lean build, axiom audit and offline bundle verification. A source
   archive is not an offline dependency bundle.

## Checks

`python3 scripts/audit_source.py` and `python3 scripts/test_v220_models.py`
are static and exact-arithmetic regressions. They do not certify any proof.
For actual verification run `bash verify.sh build`, then `bash verify.sh verify`.

---

# V215 partial source continuation of V213

This release addresses parts of V213.1, V213.2 and V215. It does not establish the full Weyl alternative, LSS theorem, continuous inverse theorem, or the main theorem. Compilation is deferred per user request. All proof scripts are unverified candidates.

- `PolarProjector.lean`: integral polar annihilation, Gram entry bound, constructed solutions of the integer normal equations, rational projector numerators and determinant bounds, orthogonality of the residual, and bounded slow image from bounded polar pairings. The selection of a full independent polar family by lattice transference and Gram nonsingularity are still inputs. The abstract dimension argument and the complete quasipolynomial bookkeeping remain to be integrated.
- `ExactPhaseSplitting.lean`: symmetric and skew phase identities, rational slow-lattice cutoff selection, integer quadratic residue invariance, and integer progression lift identity. Periodic smooth amplitude construction, Fourier inversion, uniform Gevrey derivative bounds and shell/pooling convergence are open. Lemmas 4.4–4.6 are not completed.
- `InverseTransfer.lean`: third right difference, right lattice coset translation, nilsequence phase algebra, floor interpolation identity and exact finite cutoff selection, and final separated-moment extraction. Continuous cube convergence, quantitative nilsequence construction, Fejér approximation, Gevrey interpolation and full analytic detection remain open. The LSS external interface remains an explicit unresolved input; in particular its abstract predicates are not a concrete formalization of the cited nilmanifold theorem.

Verification performed: `python3 scripts/audit_source.py` (349 modules, 1916 theorem/lemma tokens, no missing imports, cycles, unreachable modules or flagged placeholders); `python3 scripts/test_v215_models.py` (2388 exact arithmetic model regressions). No kernel verification was performed. Neither V208 nor later candidate chains are certified. V216–V221 are still pending. The main theorem gate is unchanged and no mathematical assumptions were added as global axioms.

To verify, use the existing pinned toolchain and `bash verify.sh build`, then `bash verify.sh verify`. Source checks and numerical regressions are not substitutes for Lean verification.

---

# V213 — source-only continuation of V211

## V212: birth-local compression (Lemma 3.4)

`OpenAI086/Section03_Compression/LocalBirthBridge.lean` constructs an auxiliary ambient column from the genuine birth-supported column by adding a constant private-coordinate vector outside the birth cell. It derives ambient square integrability from the local cap and measurability of the genuine extension, proves equality of the masked Bochner L² columns, and transfers the existing V111.3 compression candidate to the birth-supported local projections. The estimate retains the original pathwise budget D (not a bound on the total number of labels), mixed projection/complement words and real dyadic subtree. It relies on the earlier, still unverified V111.3 chain.

## V213: short returns for Lemma 4.3

`OpenAI086/Section04_QuadraticCharts/ActualShortReturns.lean` derives actual returns modulo P Z^d with a common integer sample count, including a coordinate representation in the scaled Minkowski body. It constructs the lattice skew integer witness from the denominator-cleared matrix, derives a common isotropy threshold from the skew-form bound, and transfers the effective quadratic return estimate to an unscaled coordinate. The Fourier-return functional bound remains an explicit input; the quantitative Fourier error, successive-minima and polar transference, rational projector heights, and complete Fourier chart expansion/detection are not discharged by this release.

## Verification and remaining work

- 346 Lean modules; 1891 theorem/lemma tokens; 59 catalog entries. Static audit: no missing internal imports, unreachable modules, cycles or explicit proof-placeholder tokens detected.
- 1920 independent exact arithmetic/model checks pass; these do not verify the Lean proofs.
- Compilation and kernel axiom verification are deferred as requested. Neither the new proof scripts nor their dependencies have been certified in this environment. Elaboration repairs may be required.
- V210 and V211 remain partial application candidates. V212 is a new full-shaped birth-local compression candidate; V213 is partial. V214–V221 and the unconditional Theorem 1.1 are open. No external inverse-theorem proof or offline Mathlib dependencies are supplied.
- The exact original main-goal interface and strict acceptance gate are unchanged.

Run `python3 scripts/audit_source.py`, `python3 scripts/test_v213_models.py`, `bash verify.sh build`, and `bash verify.sh verify` on the pinned toolchain when ready. The cumulative patch is relative to V203; the incremental patch is relative to V211.

---

# V211 — source-only continuation of V208

New modules:
- `OpenAI086/Section09_SparseCounting/ProgressionApplication.lean`: derives pair determination from the annular relations and hereditary separation, with the integer shift bound `72*B`; obtains pair multiplicity from the corrected height-bin theorem applied to one fixed tuple and the horizontal coordinates; constructs the sparse hypotheses with both pair fields derived; handles unequal role cardinalities and the side budget; uses the V208 sparse-mass candidate for the powered estimate at `p0=1-1/4160`.
- `OpenAI086/PaperProofs/PaperCoreSummation.lean`: negative amplitude-gap ratios, finite geometric series, common-shift summation, subadditivity of the original cell minimum, powered principal contributions with unpowered errors, and integration of the finite path sum against the actual measure.

These are uncompiled proof candidates. No kernel verification, no new mathematical axioms, no completed Theorem 1.1, and no claim of full Propositions 9.2/9.3. In particular the construction of `V210FrequencyTests`, side-window incidence, gap and reserve hypotheses from equations (25), (31), (32) and the earlier analytic objects is still open. The application of Hölder interpolation to the actual configuration data, all group/amplitude/frequency budgets, and their path assembly still require work. The existing V111.2/V111.3 compression candidates are retained, including complement and integral bounds; no new compression proof is claimed. V208.1/V209 kernel work is deferred at the user's request; V212–V221 are not completed. Use `bash verify.sh build` and subsequently `bash verify.sh verify` on the pinned toolchain. The strict unconditional main theorem gate is unchanged.

Static source audit only: run `python scripts/audit_source.py`. A passing audit is not a Lean proof.

---

# V208 — Lemma 9.1 full-statement source candidate

Base: V203, supplied October 5, 2026 manuscript, pp. 81–87. This release provides a source-level proof chain for the exact existing `V131UniformGeometryGoal` and `V116SparseMassGoal`, not a new weakened goal. None of the new Lean proof terms has been kernel checked. Earlier imported proof candidates also remain unverified.

## Mathematical changes

- V204: construct one indexed cover family for every actual counting block and core role, using the common grid. Empty blocks/noncore roles cannot introduce future keys. Derive the distinct-tuple occurrence bound and the last-range lower bound `rho*M^2/(8*L)`.
- V205: use the maximum reciprocal scale of the second range and minimum reciprocal scale of the last range to derive the common radius inequalities. Select all three actual role-growth witnesses with the same budget `16*K*L/rho`.
- V206: assemble the selected translator and last-range tuples, the three role-growth witnesses, and actual annular/separation inputs into the existing slab-count theorem. Handle the small-mass key branch separately. The key bound is `rho <= C*ell*K*L*delta^(1/10)`.
- V207: construct all covers internally and sum the uncovered, nonfuture-pair and future-key counts. The exact cardinality of the key type is `4*J^4*K^3`. The global exponent is `L^29/(alpha^4*kappa^24)`.
- V208: transport the sparse mass back to the original unrounded data, control the logarithmic cost by a factor of three, and choose `alpha=delta^(1/1040)`, `kappa=alpha^2`, `delta0=1/4`.

New no-extra-premise source candidates:

```lean
 theorem v208_uniform_geometry_candidate : V131UniformGeometryGoal := by ...
 theorem v208_sparse_mass_candidate : V116SparseMassGoal := ...
```

The ellipses in this README are illustrative only; the Lean source contains explicit proof scripts, not admitted tactics. These declarations may contain elaboration or mathematical errors; no successful build is claimed. They must be checked together with their entire import chain before declaring Lemma 9.1 proved.

## Verification in the authoring environment

- Static source audit: 342 Lean modules, 1860 theorem/lemma tokens, 59 catalog items; no missing internal imports, unreachable modules, cycles, missing catalog paths, or explicit banned proof-placeholder tokens.
- `python scripts/test_v203_models.py`: 5201 finite model checks passed.
- `python scripts/test_v208_models.py`: 2000 finite model checks passed. These are independent arithmetic regressions, not Lean proofs.
- `bash verify.sh build`: blocked, exit 2 (Elan not installed; GitHub DNS unavailable).
- `python scripts/audit_requested_axioms.py`: 743 requested declarations, audit not executed (Lean/Lake absent).
- `Theorem1_1_Proved` remains absent. Proposition 9.2's application to the actual progression tests, Proposition 9.3, the unresolved Sections 2–8 and Section 10, and the full main theorem remain separate proof obligations. No offline dependencies are bundled.

Run `bash verify.sh build` with the original pinned toolchain, repair all elaboration errors in dependency order, and then run the requested-axiom audit. Do not treat a source-only candidate or a passing numerical test as proof certification. The strict final theorem gate is unchanged.

---

## V203 partial development

See [V203_PROGRESS](docs/V203_PROGRESS.md) for the corrected absolute annular hypothesis, indexed block and cover construction, actual key-range and thinning candidates, and unresolved integration obligations. This is not a kernel-certified release.

# OpenAI086 — V111.1 development candidate

Base: V111. V111.1 integrates the nonempty projection-product compression estimate on real dyadic cells, derives the quantitative cutoff, and includes the empty-product case. The declarations are uncompiled candidates; full Lemma 3.4 (including complements and integrated compositions) and the unconditional main theorem are not certified. See the V111.1 section below.

---

# OpenAI086 — V110 development candidate (V109.2 + V110)

Base: V109.1. Target: the spatial moment representatives and stopping-anchor construction in Lemma 3.4, pp. 10–13 of the supplied manuscript. This release contains 41 new theorem declarations, 19 new definitions, and two finite-index instances. All are uncompiled source-level candidates.

## V109.2 — concrete dyadic geometry and root-energy assembly

- `V1092CutIndex`, `V1092RowIndex` and their sets are constructed from the actual recursive size-stop rule; the former consists of nonempty cut cells, including the added terminal generation. The latter consists of retained cells owned by the root. Prove disjointness, coverage and alignment, not just a numerical finite model.
- `v1092_root_representative` supplies the local projection support, moment-energy identity, average bound and first-layer refit identity. The cut mass, cut averages, mask count and active column bounds are derived using measured terminal cells, the stopping rule and the column birth budget. The a.e. path budget is retained as in the paper.
- `v1092_root_energy` constructs every selected representative and sums its squared norm. The local representative inputs of the V109.1 assembly are discharged by V109.2 candidates.
- `v1092RealLeaf`, `v1092WordAncestor` and the interval lemmas instantiate the measured tree using recursive left/right bisection on an arbitrary half-open Lebesgue root. They target exact fiber identities, positive leaf measures and the exact parent/child mass relation. This is actual Lebesgue geometry, not a discretization of the input functions. `v1092_real_root_energy` composes this with the representative-energy candidate. It still takes the paper's column masks, private amplitudes, L² column membership, and a.e. column/birth budgets as inputs. Outside-root birth sets are enlarged only on a null set to avoid an extraneous global containment assumption.

## V110 — first-motion anchor stages and restart budgets

- `v110NextDepth`, `v110StageDepth` construct the first threshold-crossing or terminal-cut stage with the terminal atom frozen thereafter. Stage fibers are proved to be whole physical cells. The stage partition refines, and retained-cell motion is below the threshold before the next cut.
- `v110_stage_column_refinement` constructs the parent map and stage masks, deriving the pointwise old-column decomposition for the actual local stage spans from inherited physical masks. Empty atoms contribute zero columns. `v110_stage_lemma33` applies the existing Hilbert-space lemma for row-prefix and variation bounds.
- `v110_private_motion_sq` derives the coercive increment bound without any bound on the total number of labels; only the private-coordinate lower bound is needed. `v110_restricted_energy_cap` and `v110_increment_cost` work on actual Bochner L² equivalence classes and almost-everywhere estimates. `v110_restart_budgets` derives both restart estimates from the actual representative cap, stage-variation bound and the a.e. identification of projection increments with coefficient movements.

## Outstanding obligations (not claimed solved)

1. Kernel-check all previous and new candidates with the pinned Lean and Mathlib. The authoring environment has neither Lean nor Elan and cannot resolve GitHub. Static checks do not certify a proof.
2. Instantiate V110's coefficient field with the actual last-layer projection-product coefficient vector for every cell of a size segment. Identify the terminal predicate with V109.2's size cuts, construct attempts at the T-th active anchor, and derive the a.e. increment synthesis identities, disjoint restart roots and their row-owner partitions.
3. Connect the restart coefficient to the paper's numerical cutoff, sum attempts and size segments, handle complements and averaging; finish the exact Lemma 3.4 target (V111).
4. Sections 4–10, Proposition 2.3, external LSS input and the unconditional Theorem 1.1 remain open. The strict final theorem gate is unchanged. No later roadmap milestone is claimed complete.

Three files modified; no added files. The complete archive and the patch preserve the original file limits. Run `bash verify.sh build` for the full pinned build and `bash verify.sh verify` for the strict main theorem gate. Axiom commands added to `OpenAI086Whole.lean` are requests, not a certificate.

---

# OpenAI086 — V109.1: stopping cuts and root-to-depth assembly

Base: V109. Target: Lemma 3.4, pp. 10–11 of the supplied manuscript (October 5, 2026). All added proof bodies are uncompiled source candidates.

## Mathematical changes

- Construct the first proper size-stopping cut (or the extra terminal generation) with `v1091NextCut`. Prove selection depends only on the path prefix; prove root persistence, whole-cell cut fibers, containment in the root, and alignment with retained segment cells. A nonterminal cut is a genuine stop. The additional terminal generation is explicitly below all row depths.
- `v1091_next_cut_average`: derive the fourfold average bound from the recursive size rule and the child-average inequality. `v1091_weighted_child_average`, `v1091_ancestor_mass` and `v1091_measured_child_average` derive the child-average inequality from nonnegative terminal integrals, refinement, positive child mass and the actual half-mass equality. The mass geometry of the concrete dyadic lattice must still be supplied.
- `v1091_level_patch`, `v1091_level_inner`, `v1091_level_norm_sq`: glue the disjoint actual L² pieces at each depth, derive the a.e. equality with the single containing piece, the global moment-energy identity and exact squared-norm summation. No factor counting roots or depths is introduced.
- `v1091SelectedPiece` zeros non-stopping cells. `v1091_measured_root_energy` derives the global logarithmic root-energy bound from local root support, moment-energy identities and local average caps. Selection is computed from the actual measured size-stopping rule; the conclusion sums over selected roots, not depth proxies. The coefficient is unchanged from V109: 8 D^(-2) + 3 + 7 log(D)/log(2).

## Remaining obligations

V109.1 establishes candidate cut geometry and disjoint root assembly separately. It does not yet instantiate a finite positive-mass cut index family for every selected root, prove the actual dyadic interval mass equalities in that family, or apply `v109_private_segment_bounds` to construct all the local pieces passed to `v1091_measured_root_energy`. These are explicit outstanding premises, not completed results. The anchor stopping construction and full Lemma 3.4 remain open. The V108.1 outer reduction is retained as an uncompiled candidate; Proposition 2.3 and Theorem 1.1 remain unresolved.

18 new theorem candidates, 2 definitions. Three modified files; no added files. Requested axiom checks are not executed. Kernel compilation is blocked because Elan is unavailable.

---

# OpenAI086 — V109: actual spatial moment representatives

Base: V108.1. Target: Lemma 3.4, pp. 10–11 of the supplied October 5, 2026 manuscript. All new proof bodies are uncompiled source candidates, not kernel-certified theorems.

## V109 developments

Extended `OpenAI086/PaperProofs/PaperV98CompressionColumnEnergy.lean` in place:

- `v109CutMask`, `v109MaskedColumn`, `v109Representative`: collect the labels of all segment cells containing a cut atom, restrict columns to the cut and take actual orthogonal refits in the ambient Bochner L² space.
- `v109_row_column_split` and `v109_segment_refit`: derive the coarse first-layer projection equality from the cut tiling, alignment and inherited mask construction. No coarse-column decomposition is assumed.
- `v109_ambient_refit_bound`: derive the D^5 local normalized average bound directly in the ambient measure using projection energy and the private synthesis bounds; no equality between normalized and ambient projections is assumed.
- `v109_masked_private_bounds`, `v109_private_segment_bounds`: derive the synthesis inequalities for selected labels retaining their original global private coordinates; obtain support, exact energy identity and the 4 D^5 a_K cap of the actual representative. `v109_cut_mask_card` derives the mask cardinality from the birth-label availability and a path budget.
- `v109_L2_stopping_energy`: bridge the actual L² norm and pairing identities to the V104 logarithmic estimate, allowing almost-everywhere bounds. `v109_measured_stopping_energy` supplies the finite measured-tree maximal estimate, nonnegativity, and integrability using actual terminal integrals. The resulting coefficient is 8 D^(-2) + 3 + 7 log(D)/log(2).

## Remaining obligations

The concrete dyadic stopping roots and their terminal cut families still need to be instantiated together in a single spatial construction: prove the cut alignment and positive masses, derive the cut average bound from the dyadic child relation and stopping rule, and assemble the disjoint representatives at each depth to discharge the cap, vanishing and energy identities in `v109_measured_stopping_energy`. The generic segment results do not by themselves prove this root-to-depth assembly. The anchor construction and Lemma 3.4 final compression remain open. V108.1 and all later section targets are preserved.

12 new theorem candidates and 4 definitions; 525 added lines in the mathematical module (plus two imports). Three modified files, no added files. Static archive checks: 300 files, largest direct directory 89 files, no missing internal imports or import cycles, no new explicit axiom or admitted tactic. `bash verify.sh build` is blocked because Elan is unavailable. Requested axiom checks are not executed. Lean syntax, Mathlib API and tactic correctness have not been validated. No completion claim for Lemma 3.4, Proposition 2.3 or Theorem 1.1. Next: V109.1 (root-to-depth spatial assembly), then V110 (stopping anchors).

---

# OpenAI086 — V108.1: paired scale reconstruction and outer reduction

Base: V108. Reference: supplied October 5, 2026 paper, Lemma 2.4, pp. 5–6. This is a source-level candidate for both implications of Lemma 2.4, not a kernel-verified proof.

## Mathematical changes

- `Native/OuterConcreteWindow.lean`: construct one disjoint finite translate family across all consecutive depths (`v1081_signed_family`), derive the integrability of every depth slice from the V108 joint density, and invoke the uniform C_N estimate **once** on the entire family (`v1081_reconstructed_uniform`). This avoids an artificial factor N. `v1081_raw_integrable` identifies the raw kernel with the finite sum of integrated scale densities, so reflection is not performed on an assumed-integrable raw PV.
- Construct the exact compact bounded/Schwartz test class and its L^q membership. `v1081_reflect_pointwise` and `v1081_raw_eq_paired` target the minus-oriented paired kernel with multiplier psi(t/B)-psi(t/A) and factor 1/2. The latter uses product Fubini and invariance of the one-dimensional integral under t -> -t.
- The depth range [1-n,1+n) gives A=2^(-n), B=2^n. `v1081_dyadic_paired_limit` uses a uniformly bounded multiplier and the already developed integrable paired Schwartz kernel for dominated convergence. The limiting coefficient is psi(0)=6.
- `v1081_uniform_dyadic_windows` combines the finite local estimate and V107 scalar maximal bound; `v1081_compact_tests_of_uniform` passes to the limit and divides by 6. `v1081_full_main_of_uniform` has exactly the intended uniform-local hypothesis at the concrete admissibility constants. `v1081_full_main_of_normalized` composes the existing first implication with this candidate second implication. **Proposition 2.3 remains an unproved premise.** No declaration of `Theorem1_1_Proved` has been added.
- `OpenAI086Whole.lean`: adds 11 requested axiom checks (not executed).

## Verification and next work

21 theorem candidates and 9 definitions added to an existing source module. No new source file, explicit axiom, or intentionally admitted proof. Static internal import graph has no missing modules or cycles. `bash verify.sh build` returned exit 2 (`BLOCKED: install elan ... first.`). The new proof terms, earlier dependencies, and requested axiom checks have not been elaborated against the pinned Lean/Mathlib versions; API names, tactics, and types may require repairs. This candidate does not establish Proposition 2.3, Theorem 2.2 unconditionally, or Theorem 1.1 unconditionally. Sections 3–10 unchanged. Next mathematical milestone: V109, actual spatial moment representatives for Lemma 3.4; incremental kernel validation of the V108.1 chain is strongly recommended before treating Lemma 2.4 as closed.

## Previous release notes

# OpenAI086 — V108: finite continuous reconstruction

Base: V107. Source specification: October 5, 2026 paper, Lemma 2.4, pp. 5–6. This release advances the actual continuous integral, not a finite proxy. The Lean toolchain is unavailable in the execution environment; all new declarations are uncompiled candidates. No main-theorem certificate is claimed.

## Mathematical changes

`Native/OuterConcreteWindow.lean` now develops the following chain:

- `v108_integrable_compact_bound`: measurable bounded functions supported on a compact set are integrable.
- `v108_progression_measurable`, `v108_progression_bound`, `v108_progression_zero`: the actual four-input progression product.
- `v108_kernel_time_zero`, `v108_local_integrable`: genuine local integrability using compact slot-zero support and the concrete temporal support; no assumed Fubini premise.
- `v108_fixed_scale_integral`: supplies the integrability premise of V104's fixed-scale spatial summation.
- `v108_joint_scale_integrable`, `v108_scale_fubini`: bounded, compactly supported joint scale/spatial integrand; interchange of b and the two-dimensional Lebesgue integral.
- `v108_scale_weight_identity`: the exact identity for db/b times a^(-1) at a=b*2^(-n).
- `v108_phi_fourth_zero`, `v108_scalar_window`: treatment of the t=0 value and the signed consecutive-depth scalar telescope.
- `v108_depth_integral_identity`, `v108_consecutive_reconstruction`, `v108_exists_consecutive_reconstruction`: the actual finite integrated translate sums give the difference of third jets divided by t. The final existence theorem chooses the spatial windows from V104; it does not assume their existence or joint integrability.

The test class used in these candidates is bounded measurable data with compact support in slot zero (sufficient for bounded compact tests and Schwartz inputs). The reduction to the full Schwartz testing theorem is not yet assembled. In particular, a remaining proof must identify the sum of integrated depth contributions with a single `v104SignedTranslateSum` finite family, apply the V107 cubic bound, identify the reconstructed raw window with the reflected paired PV window, and pass to a cofinal dyadic scale limit. No claim of a complete Lemma 2.4 or Theorem 1.1 is made. The uniform local bound (Theorem 2.2) is itself still unproved. Sections 3–10 are unchanged.

`OpenAI086Whole.lean` adds eight requested axiom checks. Mathlib API documentation for `IntegrableOn.of_bound`, `IntegrableOn.integrable_of_forall_notMem_eq_zero`, and product-measure integration was consulted; the pinned revision has not been compiled, so API/elaboration repairs may be required.

## Verification

`bash verify.sh build` was attempted and returned exit 2: `BLOCKED: install elan ... first.` The strict verification gate is unchanged. The archive preserves every original file and both source-file limits (300 files total, at most 100 per direct folder). No new explicit placeholder proof or axiom was intentionally added. Build and axiom verification remain pending.

## Previous release notes

# OpenAI086 — V107: unweighted scalar maximal theorem

Base: V106. Compilation is deliberately deferred at the user's request. All new proof bodies are uncompiled candidates, not kernel certificates.

## Mathematical changes

- `PaperProofs/PaperMixedNormPower.lean`: finite longest-interval selection with disjoint selected intervals and threefold covering; finite weak-type estimate; exact rational superlevel union and countable continuity from below; weak (1,1) estimate for `v101Maximal`; subadditivity and bounded-input estimate; refined tail distribution; strong power bound for bounded inputs via two layer-cake applications (Lebesgue measure and the measure with density f); monotone truncation and the full measurable nonnegative strong power estimate `v107_strong_unweighted`. The explicit finite candidate power constant is `6*p*2^(p-1)/(p-1)` for p>1. No weak or strong maximal theorem is supplied as a theorem parameter in this candidate.
- `Native/OuterConcreteWindow.lean`: `v107_mq_power`, `v107_maximal_integral_cubic` and `v107_signed_cubic_bound` connect the actual unweighted estimate to the cubic maximal integral and the finite signed-window estimate. The uniform C_N estimate remains the intended paper premise. The full progression-form Fubini, scale-window identification and limit assembly remain open. These are not proofs of Proposition 2.3 or Theorem 1.1.
- `OpenAI086Whole.lean`: adds requested axiom checks, not executed.

Mathlib API references consulted: `Analysis/SpecialFunctions/Pow/Integral`, `MeasureTheory/Measure/WithDensity`, `MeasureTheory/Integral/Lebesgue/Basic`, `MeasureTheory/Integral/Lebesgue/Add`, `MeasureTheory/Measure/Continuity`, `Analysis/SpecialFunctions/Pow/NNReal`, `Data/Finset/Card` (online documentation, not a build against the pinned revision). API and tactic repairs may be needed.

The full weighted scalar theorem and Rubio de Francia extrapolation in Lemma 7.1 remain open. Sections 3–10 otherwise unchanged. Next milestone: close continuous reconstruction (V108). Offline bundling and compilation remain deferred. All previous source files retained; no new finite proxy models.

## Previous release notes

# OpenAI086 — V106: concrete quantitative Gevrey cutoff calculus

Base: V105. Manuscript: October 5, 2026, Lemma 2.4, pp. 5–6. Compilation is deliberately deferred at the user's request. This release adds 43 mathematical theorem candidates and 13 definitions/abbreviations, with 798 net additional Lean lines in existing files (including requested axiom checks).

## V106 changes

- `Native/OuterSmoothCutoffs.lean`: identifies the V105 exponential bump with Mathlib `expNegInvGlue`, derives boundary-jet vanishing and global derivative bounds, uses a polynomial base for a fixed derivative horizon, implements a Leibniz reciprocal recurrence and quantitative inverse bound, identifies the actual `Real.smoothTransition` quotient, and estimates the spatial step and partition jets. A list of differentiated monomials gives the actual temporal cutoff jets of `x^3 * Real.smoothTransition (4-x^2)`, with degree and coefficient-mass estimates and a uniform horizon bound.
- `Native/OuterConcreteWindow.lean`: combines the cutoff bounds with the previous rescaled mixed-partial formula, derives a power envelope with the fixed candidate constant `v106RegularConstant = 1000 * exp 2`, and supplies joint finite-order smoothness. `v106_window_regular` targets the exact existing `V104WindowRegular` without an additional Gevrey hypothesis; `v106_signed_uniform_bound` specializes the existing conditional finite-window estimate to that constant. The remaining uniform local estimate, strong maximal theorem, and complete scale/Fubini bridge are not proved by this work.
- `OpenAI086Whole.lean`: requests axiom reports on the new principal candidates. These commands have not been executed.

API reference inspected at the pinned Mathlib revision: `Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean`, `Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean`, `Mathlib/Analysis/Calculus/IteratedDeriv/Defs.lean`, `Mathlib/Data/Nat/Choose/Bounds.lean`. The new proofs are independent source candidates and may need elaboration, tactic and API repairs. No new explicit axiom or placeholder proof is intentionally introduced. The final regularity constant and exact statement remain unverified until Lean runs.

The mathematical development of Sections 3–10 is unchanged; Theorem 1.1 remains open. The next workstream is the strong unweighted scalar maximal theorem, followed by full continuous reconstruction. The offline bundle and kernel verification remain deferred. The original source-file limits are maintained.

## Previous release notes

# OpenAI086 — V105: quantitative bump calculus, dyadic scale identity, and cut patching

Base: V104. Reference: October 5, 2026 manuscript, Lemmas 2.4 and 3.4 (pp. 5–6, 10–13).

Compilation is explicitly deferred at the user's request. All 37 new theorem declarations below are uncompiled proof candidates, not kernel certificates. The 9 new definitions/abbreviations and 628 added Lean lines extend existing modules; no new files or finite proxy goals are introduced.

## Changes

- `Native/OuterSmoothCutoffs.lean`: explicit exponential bump `v105ExpBump`, derivative-term recursion `v105BumpTerms`, coefficient mass and degree estimates, positive-branch actual iterated derivative formula `v105_bump_derivative_formula`, positive-branch quantitative bound `v105_exp_bump_positive_gevrey` (2^n n! (2n+1)^(2n)), quadratic decay `v105_bump_jet_vanish`, negative-branch vanishing, and `v105_transition_denom_lower` (global exp(-2) lower bound for E(x)+E(1-x)). Boundary gluing at zero, identification with the Mathlib transition, reciprocal/product/composition quantitative estimates for the concrete cutoffs remain open.
- `Native/OuterConcreteWindow.lean`: `v105_rescaled_partial_formula` is the exact mixed-derivative identity for the original complex kernel with factor D a^(-i-j). `v105_concrete_partial_bound` gives a bound r^(-i-j) 3072*128^(i+j)*B^2 for r=128a, conditional on bounds B for the indicated cutoff jets. This does NOT prove `V104WindowRegular`: the concrete all-order cutoff bounds and joint smoothness condition are not yet discharged. `v105_concrete_dyadic_telescope` uses the actual temporal jets, the FTC on b in [1,2], and telescoping of successive dyadic endpoints. It supplies the scalar finite scale identity, not the joint Fubini/integrability bridge for the progression form.
- `Versioned/PaperV45CutRefit.lean`: `v105_cut_patch` derives that the actual Bochner L² representative agrees a.e. with its local refit on each disjoint cut atom and vanishes off the union; `v105_cut_rep_ess_bound`, `v105_cut_rep_support`, and `v105_cut_rep_paper_bound` transfer local bounds and support without any cut-count factor. The actual stopping partitions, normalized-to-global refit bound and average cap still need to be constructed/proved. The full Lemma 3.4 remains open.
- `OpenAI086Whole.lean`: theorem-specific axiom commands added, not executed.

## Remaining major gaps

- Verify and repair source when compilation is requested; populate and independently test the offline bundle.
- Lemma 2.1: full candidates awaiting verification.
- Lemma 2.4: boundary gluing and quantitative transition calculus; actual cutoff admissibility; unweighted scalar maximal theorem; signed-window Fubini and limit assembly.
- Lemma 3.4: actual spatial stopping cuts, moment representatives with local normalized bounds, anchor refinement/packing and full logarithmic compression.
- Sections 4–10 and unconditional Theorem 1.1: unchanged in this iteration; inverse theorem remains an external dependency and the major conditional estimates remain conditional.

The existing strict `verify.sh` gate is preserved. When ready to compile on a machine with the pinned toolchain, use `bash verify.sh build`. The source archive retains 300 files and does not include populated external dependencies. No successful Lean build or axiom audit is claimed.

---

# OpenAI086 — V104: finite signed windows and stopping-representative energy

Base: V103. Paper: October 5, 2026 manuscript, pp. 5–6 and 10–13.

## New mathematical source (uncompiled)

- `Native/OuterConcreteWindow.lean`: `v104_spatial_sum_fixed` and
  `v104_uniform_spatial_window` choose a single finite translation window
  for all spatial test points and b in [1,2] at a fixed depth. The
  concrete kernel sum telescopes to the fourth cutoff derivative.
  `v104_translate_trunc_integrand`, `v104_translate_trunc_form`, and
  `v104_compact_inputs` use the support bound |t| <= 3a and the compact
  slot-zero input to construct a common compact truncation of a finite
  family of translates without altering their local forms.
  `v104_signed_le_mass`, `v104_signed_integral_le_mass`, and
  `v104_signed_uniform_bound` establish candidates for the signed finite
  scale-parameter integral bound from the earlier absolute estimate,
  with noncompact L^q inputs allowed in slots 1–3. The quantitative
  Gevrey premise `V104WindowRegular` is still open.
  `v104_maximal_integral_cubic` combines the cubic maximal estimates and
  three-factor Holder into a single finite constant, conditional on the
  scalar weighted maximal theorem. `v104_schwartz_cubic_norm` is the
  exact conversion to the existing L³ Schwartz embedding.
  `v104_fixed_scale_integral` transfers the finite spatial sum through
  actual Lebesgue integration at one scale, conditional on integrability
  of each term. The dyadic b-to-a change of variables, full finite-window
  Fubini and integrability bridge to the paired PV window still remain.
- `Versioned/PaperV47StoppingBudget.lean`: `v104_stop_statistics` proves
  candidate identities between the actual recursive stopping list and
  finite depth sums. `v104_actual_path_split` derives the low-average
  bound and high-root logarithmic count from that algorithm.
  `v104_low_representative_sum` and
  `v104_representative_energy_from_depths` connect these to the actual
  integrated representative-energy estimate, including zero maximal
  values. The spatial patching of the moment representatives, integrability,
  moment identities, and the maximal bound are still premises; the
  spatial stopping-anchor refinement and full Lemma 3.4 remain open.
- `OpenAI086Whole.lean`: appended theorem-specific axiom-audit commands.

No new files or finite proxy goals were introduced. The source archive
retains 300 files. A build attempt (`bash verify.sh build`) returned exit
2 because Lean/Lake/Elan are missing. All new declarations are uncompiled
proof candidates, not kernel certificates. `verify.sh verify` remains a
strict gate for the exact unconditional main theorem, which is absent.
The offline dependency bundle has not been populated. Sections 4–10
are not advanced by this revision. Use the pinned toolchain when running.

## Run

```bash
bash verify.sh build
# Only after a successful build and a real unconditional theorem:
bash verify.sh verify
# Export a populated offline bundle on a compatible machine after build:
bash verify.sh bundle ../lean_offline_V104.tar.gz
```

The remaining priority is to verify/repair source candidates, establish
quantitative Gevrey derivatives, prove the scalar strong maximal and
weighted extrapolation theorems, finish the signed scale-window identity,
and construct the actual representative and anchor partitions. Then
continue with Sections 4–10 and Theorem 1.1. No completion percentage is
inferred from the number of theorem declarations.

---

# OpenAI086 — V103: maximal measurability, Hölder, and row ownership

Base: V102. Reference: October 5, 2026 manuscript, Sections 2, 3.4 and 7.1.

## New source candidates (not compiled)

- `PaperProofs/PaperMixedNormPower.lean`: constant-one A_p certificate,
  rational interval enlargement, extended-real mass limit, exact equality
  of the actual maximal operator with a countable rational-interval
  supremum, measurable parameterized maximal operator, Tonelli
  measurability bridge, measurable inner magnitudes, and a candidate for
  the existing `V101WeightedMixedMaximalGoal` from the scalar weighted
  maximal and Rubio de Francia inputs. Those two analytical inputs remain
  open; the formulation covers jointly measurable nonnegative inputs.
- `Native/OuterConcreteWindow.lean`: equality of the original M_q with
  the q-root of the actual maximal operator, its measurability, constant
  weight specialization of the strong maximal input, two applications
  of Hölder for three factors, slot-zero times cubic maximal moments,
  and monotonicity under indicator truncation. The strong scalar maximal
  theorem, compact-support equality of local forms, quantitative Gevrey
  estimates and signed window reconstruction remain open.
- `PaperProofs/PaperV98CompressionColumnEnergy.lean`: sum attempt rows by
  unique owner, and compose the two-level packing budgets into the final
  squared estimate of Lemma 3.4. Conditional on the actual spatial packing,
  refit and anchor constructions; no new finite proxy target.
- `OpenAI086Whole.lean`: appended axiom audit commands for the new candidates.

## Running and limits

Run `bash verify.sh build` in a network-enabled WSL environment with the
pinned Lean/Mathlib versions; use `bash verify.sh verify` for the strict
unconditional theorem gate. See V101 for offline export instructions.
Neither Lean nor Lake nor Elan is available in the authoring environment.
The new candidates may have elaboration/API errors and are not proof
certificates. No unconditional main theorem or populated offline bundle
is provided. All 300 source files remain; the archive is not offline-ready.

Historical V102 and earlier notes follow.

---

# OpenAI086 — V102: weighted mixed norms and outer maximal bridge

Base: V101. Reference: October 5, 2026 paper, pp. 5–6 and 52–53.

## Current status (not a proof certificate)

V102 extends the existing continuous analytic development in place. No new
source files or finite proxy targets are introduced. Eight new theorem bodies
are **uncompiled candidates**, with two new definitions and one abbreviation.

- `PaperProofs/PaperMixedNormPower.lean`: `V102LiftMeasurable` records the
  technical measurability premises for Tonelli, and `V102LiftFamily` quantifies
  over all finite auxiliary measure spaces in Type. `v102_lift_family_bound`
  preserves the characteristic-dependent bound when taking an inner norm at
  the same exponent. `v102_two_extrapolations` implements t -> s -> r with
  constants uniform across the auxiliary spaces. `v102_actual_mixed_pair` and
  `v102_mixed_maximal_of_weighted_inputs` connect this to the actual maximal
  operator and iterated mixed norms. The scalar weighted maximal theorem and
  Rubio de Francia extrapolation remain unproved inputs. Joint measurability
  of the actual maximal operator and derivation of the lift-measurability
  conditions remain open; this is not the full Lemma 7.1.
- `Native/OuterConcreteWindow.lean`: `v102_mq_le_maximal_root` connects the
  actual Section 2 maximal operator to the Section 7 nonnegative maximal
  operator. `v102_maximal_bounded` and `v102_bounded_mq` give candidates for
  the L-infinity test slot. `v102_mq_power_of_scalar_maximal` derives the
  L^p power estimate from the scalar weighted maximal input, the constant
  weight's A_(p/q) certificate, and measurability of the density. It covers
  p=3, 2<q<3 once these premises are supplied. The Gevrey, signed window,
  compact truncation and final Holder steps are still open.
- `verify.sh`: inspect the actual Git HEAD and tracked-file status of each
  Git dependency, not just the lockfile. This is a stricter source check,
  not a full supply-chain attestation; untracked files are not checked.
  `bash -n verify.sh` passed; `bash verify.sh build` exited 2 because elan,
  Lean and Lake were unavailable. The new Git check was not exercised on
  real downloaded dependencies. No offline bundle or kernel report exists.

Remaining: compile the exact Section 2 candidates, establish quantitative
Gevrey bounds, finish signed window reconstruction, complete Lemma 3.4,
prove the inverse theorem input, actual adaptive localization, weighted
maximal and extrapolation dependencies, square energy, sparse counting,
core estimates and final absorption. Theorem 1.1 is still open.

Historical V101 and earlier notes follow.

---

# OpenAI086 — V101: verification and exact analytic continuation

Base: V100. Reference paper: October 5, 2026, 93 pages; SHA-256
`24b584066ae76b2f28dc03d32a2b0a2cdc3b4f92e0e82f4a3d133f28ccc5a936`.

## Current status (not a proof certificate)

V101 adds actual continuous weighted mixed-norm definitions (Lemma 7.1),
weighted Tonelli and section-integration candidates, an integrated absolute
translate-mass bound (Lemma 2.4), and a stage-derived anchor-energy bound
and actual row estimate (Lemma 3.4). All new Lean proof bodies are **uncompiled
candidates**. The main theorem is still open. Neither the scalar weighted
maximal theorem, Rubio de Francia extrapolation, nor the LSS inverse theorem
is established by this revision. No new finite proxy models are introduced.

### Mathematical changes

- `PaperProofs/PaperMixedNormPower.lean`: `v101Maximal`, `v101ApCharacteristic`,
  `V101Ap`, `v101WeightedMixedNorm`, `V101WeightedMixedMaximalGoal`, and explicit
  weighted scalar and extrapolation input contracts. The target is for
  jointly measurable nonnegative extended-real functions (Type-level 0
  spaces), with local integrability included in the weight definition.
  The representative/general-input extension and both extrapolations remain
  open. `v101_weighted_power_tonelli` and `v101_lift_weighted_sections` give
  the continuous integration step with explicit measurability premises.
- `Native/OuterConcreteWindow.lean`: `v101_integrated_translate_mass` applies
  V100 on the actual scale parameter b and integrates the nonnegative
  finite translate sum over [1,2] with weight 1/b. This is not the signed
  window identity; Gevrey regularity, compact truncation, and maximal
  estimates remain open.
- `PaperProofs/PaperV98CompressionColumnEnergy.lean`:
  `v101_stage_anchor_energy` obtains the squared logarithmic prefix bound
  from the existing nested stage projections. `v101_attempt_stage_rows`
  plugs it into the actual V100 row estimate, removing the standalone
  anchor-energy hypothesis; spatial refinement, local synthesis and
  coefficient-motion conditions are still explicit premises. The full
  stopping and size-segment construction remains open.

### Build, verification, and offline export

On network-enabled Linux/WSL, install elan from its official project first.
Then run from this directory:

```sh
bash verify.sh build
bash verify.sh verify
```

`build` checks the pinned Lean version and Mathlib revision in the generated
Lake manifest, builds the whole project and runs its current axiom checks.
`verify` additionally requires a real unconditional declaration
`OpenAI086.Theorem1_1_Proved : OpenAI086.V41FullMainGoal` and audits the
axioms of a wrapper with exactly that type. Only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound` are allowed by that gate.
This does not verify the accuracy of every paper statement or every indexed
result. Source builds and theorem verification are separate outcomes.

After a successful network-enabled build, create a populated offline bundle:

```sh
bash verify.sh bundle /absolute/path/outside/project/lean-offline.tar.gz
```

It copies the Lean sysroot, lockfile, package checkouts, build artifacts and
source to a tarball. Extract it on a compatible OS/architecture, enter its
`project` directory, and run with network access disabled:

```sh
bash verify.sh offline-build
bash verify.sh offline-verify
```

The offline commands skip Lake update and cache retrieval; a real offline
rebuild must still be tested on a populated bundle with networking disabled.
The 300-file limit concerns the source archive only, not external dependencies,
compiler distributions or generated build files, which necessarily exceed it.
The build/verification logs are in `.verification/` when Lean is available.

**Actual authoring-environment test:** `bash -n verify.sh` passed;
`./verify.sh build` exited 2 because elan/Lean/Lake are absent. GitHub DNS
resolution also failed. No lockfile or offline bundle was fabricated, no
Lean kernel report was obtained, and the final theorem gate was not reached.

Historical notes below are preserved, not current status claims.

---

# OpenAI086 — V98: exact analytic dependency continuation

Base: V97. Paper: October 5, 2026, 93 pages, SHA-256
`24b584066ae76b2f28dc03d32a2b0a2cdc3b4f92e0e82f4a3d133f28ccc5a936`.

## V98 status

15 new theorem declarations, 354 source lines in three modules. All are uncompiled proof candidates. No full compression theorem or main theorem is claimed. Existing source bodies are preserved.

- `Native/LocalNormBridge.lean` (Lemma 2.1): actual normalized finite-exponent Lp norm-to-moment bridge, a.e. representative invariance, and the mixed estimate with the exact product of positive finite local norms. Essential L-infinity, zero/infinite norms and the vector-valued statement remain open.
- `Native/OuterConcreteWindow.lean` (Lemma 2.4): concrete partition support, bounded third derivative by compactness, all four scaled marginal cancellations, shifted-grid cell assignment (D=128), and convergence of the concrete paired windows to six times the tested PV form. Quantitative Gevrey bounds, full admissibility and the uniform local-to-window estimate remain open. Smoothness and compactness alone do not certify Gevrey regularity.
- `PaperProofs/PaperV98CompressionColumnEnergy.lean` (Lemma 3.4, p.12): squared Bochner L2 norm integral identity; pointwise D^3 column-energy budget; integrated bound on actual restricted birth-supported columns; application to coefficient-error rows without assuming the integrated column-energy bound. Original birth-support, norm caps, pathwise multiplicity, coefficient error budget and row contraction remain premises. The full anchor construction and depth-independent compression theorem remain open.

All other paper targets retain their V97 status. No new explicit axioms, sorry/admit tactics, external proof imports or finite proxy models were introduced in the new modules. Static checks are not kernel verification. Lean and Lake unavailable in authoring environment; GitHub DNS resolution failed. Verify in network-enabled WSL:

```sh
lake update
lake exe cache get
lake build
lake env lean OpenAI086Whole.lean
```

The whole entrypoint requests axiom reports. Inspect actual successful output before calling any result verified.

---

# Historical V97 notes

# OpenAI086 — V97: native Section 2 continuation

V97 continues the supplied V96 source and the exact October 5, 2026 paper
(SHA-256 `24b584066ae76b2f28dc03d32a2b0a2cdc3b4f92e0e82f4a3d133f28ccc5a936`).
The new proof bodies are **uncompiled candidates**, not kernel-verified results.

## Changes in V97

- `Native/LocalMixed.lean`: the actual continuous pair-integral formula with
  Jacobian `|b-a|⁻¹` for any distinct real slopes; all six progression pair
  endpoints; a pointwise two-largest-product argument for the entire
  reciprocal exponent polytope; a continuous admissible-kernel estimate
  with local normalized power moments and positive norm upper bounds, also
  treating a zero reciprocal exponent via a pointwise L∞ bound. No
  interpolation theorem or target inequality is assumed. The constant 48
  comes from 12 ordered distinct pairs, each with density integral ≤2r.
  The bridge to `V41Lemma21Scalar` for arbitrary a.e. inputs, essential
  suprema, zero/infinite norms and vector-valued inputs remains unproved.
- `Native/OuterSmoothCutoffs.lean`: concrete step `smoothTransition (3*x-1)`
  and odd cutoff `x^3 * smoothTransition (4-x^2)`; derivative jets, flat
  tails, third derivative at zero equal to 6, spatial partition identities,
  whole-line marginal cancellation and pointwise scale limit. The
  quantitative Gevrey bound with one constant for all derivative orders
  is still missing, as are rescaled admissibility and the uniform window bound.
- `Versioned/PaperV41LocalTargets.lean`: the smoothness clause now explicitly
  requires `ContDiff` at every finite natural order. This avoids conflating
  smoothness with analyticity in Mathlib versions where `⊤` means analytic
  rather than C-infinity. This is a mathematical statement correction to
  match the paper, not a relaxation of its derivative bounds. The sole
  direct projection of that clause in `Native/LocalL2.lean` is adjusted to
  obtain continuity from order zero. All other earlier source is retained.
- Both entrypoints import/check the new declarations and request axiom reports.

## Remaining obligations

| Paper target | V97 status |
|---|---|
| Lemma 2.1 | Mixed-moment estimate candidate; exact norm and a.e. bridge open |
| Lemma 2.4(i) | V94 end-to-end candidate, still unverified |
| Lemma 2.4(ii) | Explicit smooth cutoff and scale limit candidates; Gevrey and uniform window estimate open |
| Lemma 3.4 | Full depth-independent compression incomplete |
| Lemma 3.5(2), Lemma 8.6 | Earlier corrected statements retained; downstream checks needed |
| Lemma 4.3, Theorem 4.7 | Quantitative Weyl proof and verified LSS dependency open |
| Sections 5–6 | Actual adaptive approximation and localization incomplete |
| Section 7 | Weighted mixed-norm maximal inequality and block comparison open |
| Proposition 8.9 | Unconditional square-energy estimate open |
| Lemma 9.1, Propositions 9.2–9.3 | Sparse counting and powered core estimates incomplete |
| Section 10, Proposition 2.3 | Final analytical absorption remains conditional |
| Theorem 1.1 | Unconditional main theorem not established |

## Verification

The authoring environment lacks `lean` and `lake`; GitHub DNS lookup also
failed. No Lean elaboration, compilation, or axiom audit was possible.
Use the pinned build instructions below. Static archive/import checks are
not kernel certification. There are no new explicit axiom declarations or
`sorry`/`admit` tactics in the two new modules. No simplified finite proxy
models were added. The previous source-only file limits are maintained.

---

## Historical V96 README

# OpenAI086 — V96 restructured

This is a source-layout refactor of V96, not a new mathematical proof version. All original Lean declaration bodies, namespaces, checks and explicit proof obligations are retained. The theorem remains incomplete. Imports are rewritten for the new module paths. The pinned Lean and Mathlib revisions are unchanged.

## Layout

| Directory (direct files) | Count |
|---|---:|
| `.` | 6 |
| `OpenAI086` | 1 |
| `OpenAI086/Combined` | 11 |
| `OpenAI086/Finite` | 39 |
| `OpenAI086/Foundations` | 75 |
| `OpenAI086/Native` | 22 |
| `OpenAI086/PaperProofs` | 88 |
| `OpenAI086/PaperTargets` | 8 |
| `OpenAI086/Versioned` | 44 |

Total files: **294** (including this README and the module map). Each directory has at most 100 direct files. The project namespace directory necessarily contains its subdirectories.

- `Native`: unchanged continuous-analysis file layout.
- `PaperTargets`: original finite proxy targets consolidated by paper section (4–9); none promoted to an actual proof.
- `Combined`: small independent proof modules consolidated by mathematical topic.
- `Foundations`, `Finite`, `PaperProofs`, `Versioned`: relocated original modules; public theorem names remain unchanged.
- `MODULE_MAP.tsv`: old import name to new import name for every original Lean module. Update any external imports using this mapping.

## Verification status

Static checks: every original non-import body is preserved verbatim; every internal import resolves; no cycles in the new import graph; every module reachable from the original entrypoints remains reachable. No proof is added or deleted. Consolidation may affect elaboration through imported notation or instance visibility, and moving modules changes internal private-name mangling. Lean/Lake are unavailable here, so a successful build and axiom audit remain required. The file counts exclude generated `.lake` dependencies and build outputs.

## V96 proof history and build instructions

The following original README is retained for its mathematical status and history. Its module paths refer to the old layout; use `MODULE_MAP.tsv` for their new locations.

# OpenAI086 — Native Lean 4 formalization

Independent, incomplete formalization of *An L³ Bound for the Trilinear Hilbert Transform* (93 pages, October 5, 2026). This source-only distribution is V96, continuing V95, V94, V93, V92 and the cleaned V91 repository. It uses Lean 4 and Mathlib, without a separate paper-specific proof repository.

## Build

Requires Git, network access for the initial dependency setup, and Elan (Lean's toolchain manager). Run from the extracted project directory on Linux or WSL:

```bash
# If Elan is not installed:
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
export PATH="$HOME/.elan/bin:$PATH"

# The project pins the toolchain and Mathlib revision.
elan toolchain install leanprover/lean4:v4.36.0-rc1
lake update
lake exe cache get
lake build
```

To replay the main development entrypoint explicitly:

```bash
lake env lean OpenAI086Whole.lean
```

## Source layout

- `OpenAI086/`: native mathematical definitions, proof candidates, and intermediate developments, including `Native/`.
- `OpenAI086.lean`: aggregate library imports and checks.
- `OpenAI086Whole.lean`: default build target and development checks.
- `lakefile.toml`, `lean-toolchain`: pinned build configuration.

## Proof history (V92–V94)

V92 adds `OpenAI086/Native/LocalQ.lean`, a native continuous proof candidate for the equal-exponent estimate used on p. 4 of the manuscript. It uses the existing continuous two-pair L² estimate, almost-everywhere representative invariance of progression coordinates, normalized cell measure, and monotonicity of Lp norms on probability spaces. The new declarations `local_q_bound`, `CN_le_depth_native`, `CN_finite_native` and `CN_spec_finite_native` no longer take `LocalQBound` as a premise. The latter retains the finite-maximal-integral hypothesis. The original conditional declarations are kept for compatibility. This does not establish the entire exponent polytope of Lemma 2.1, the uniform-in-depth estimate, or the outer reduction. All new declarations are uncompiled proof candidates.

V93 adds `Native/OuterGeometry.lean` and `Native/OuterSparse.lean`. The first constructs actual parents and ancestors in the shifted dyadic lattice (integer offsets, including negative depths), proves nesting of overlapping cells, selects inclusion-maximal first stops from the four mass tests, and derives disjointness, coverage, the retained mass bound and quarter-length packing. The second constructs measurable good sets and derives their three-quarter volume and the 4/3 maximal-integral charging bound. The conditional recursive-root criterion is explicit: strictly finer overlapping roots must lie in an earlier root's stopped union. Positive finite root averages are assumed for the mass packing; the zero-average branch, normalizing the original four inputs, recursive root/segment construction, the use of Proposition 2.3 and the Gevrey/PV kernel reconstruction are not yet completed. These are new proof candidates, not a verified proof of Lemma 2.4. No new simplified finite targets or external axioms are added.

V94 adds three native modules following Lemma 2.4 on pp. 4–5:

- `Native/OuterNormalization.lean`: actual normalized q-mass and local norm, zero root contribution, and scaling the four original functions by the reciprocals of `16^(1/q) a_j`. `outer_normalized_segment` applies the existing Proposition 2.3 target to the retained rooted tree.
- `Native/OuterRecursion.lean`: actual retained and stopped subtrees, strict reduction in the number of available cells, disjoint splitting of summation cells and Lebesgue integrals, and the recursive estimate `outer_root_bound`. Charging locally to each root's good set is equivalent to disjoint good-set charging in the paper.
- `Native/OuterAbsorption.lean`: fills missing ancestors in each maximal summation root (an equivalent choice to starting all roots at a common coarsest depth), preserves the original summation set and depth range, derives `C_N <= K(q)(A+c*C_N)` with `K(q)=16^(4/q)*(4/3)`, and absorbs using finite `C_N`. The candidate `outer_uniform_of_normalized` has precisely `V41NormalizedAbsorptionGoal` as the paper-specific premise, plus positive fixed admissibility margin. This is the first implication in Lemma 2.4, not an unconditional proof of Theorem 2.2 or the second implication in Lemma 2.4.

All V94 declarations are uncompiled proof candidates. Lean and Lake are not installed in the current authoring environment. The use of Mathlib lemma names, tactic searches and elaboration has not been verified. A successful build and axiom audit are required; no completed machine-verified result is claimed. The full exponent polytope of Lemma 2.1, the Gevrey kernel and principal-value reconstruction, Lemma 3.4, and the analytic dependencies of Proposition 2.3 remain open. No new finite proxy target or explicit axiom is introduced.

The original main theorem and bounded extension targets remain in `PaperStatement.lean` and `PaperV41MainGoal.lean`. There is no unconditional native proof of the main theorem yet. The exact LSS inverse theorem, full interpolation, compression, adaptive localization, weighted maximal estimates, side/core counting, and final absorption remain incomplete. V232 PDF review confirms Lemma 3.5(2) needs no dimension-factor correction; the terminal inclusion in Lemma 8.6 must be justified. The LSS interface remains an external assumption.

The archive contains source and build configuration only. All original V91 mathematical modules are retained; the two aggregate entrypoints import/check the V92–V94 additions. Static import checks are not kernel verification. Lean and Lake were unavailable in the authoring environment and dependency fetching was blocked by network/DNS access; no successful build is claimed. Build with the pinned toolchain, and inspect the V92–V94 `#print axioms` output after successful compilation. Even a successful development build would not certify the whole paper until the original main theorem is established without paper-specific hypotheses.

## V95 — continuous kernel and scale limit (Lemma 2.4, pp. 5–6)

Three new native modules follow the original manuscript rather than adding finite proxy targets:

- `Native/OuterKernel.lean`: expands the exact differential kernel as `ω φ'''' − 6ω'φ''' + 11ω''φ'' − 6ω'''φ'`. Each directional primitive omits one of the original factors. Candidate proofs derive whole-line marginal cancellation from compactly supported derivative jets, and spatial summation from the partition of unity and its first three differentiated identities.
- `Native/OuterLattices.lean`: constructs actual lattices at integer depths with lengths `r0 * 2^(-n)` and offsets `0, ±r/3` alternating sign. The nesting identities have proof candidates, rather than abstract assumptions. Uniform-margin cell assignment and bounded multiplicity remain open.
- `Native/OuterScaleLimit.lean`: uses windows `[1/(n+1), n+1]`, the exact integrated scale kernel and reflection of the original plus progression. It reuses the concrete Schwartz PV and joint integrability estimates from V25, with a candidate dominated-convergence proof on the product Lebesgue measure. The compact-testing implication retains the uniform window bound as an explicit premise. A candidate measurability proof removes the separate measurability premise from the final compact-testing interface.

### Remaining hypotheses in the second implication of Lemma 2.4

1. Construct an odd compactly supported Gevrey φ with φ'''(0) nonzero and a compactly supported Gevrey ω with integer translates summing to one. Prove derivative bounds and the differentiated partition identities (currently hypotheses of the spatial-sum candidate).
2. Assign each rescaled kernel to a cell with an interior margin in the three grids, establish uniform derivative bounds and admissibility after scaling, and bound multiplicity.
3. Prove the local-to-window estimate including finite spatial truncation, integration over b with db/b, the uncentered Hardy–Littlewood maximal theorem in the needed L³ range, and the norm/compact truncation bridges. Raw window integrability is still a premise of `outer_raw_window_pair`.
4. Apply the candidate window-limit and testing results to conclude the exact main statement. The first implication of Lemma 2.4 still takes Proposition 2.3 as its premise, as in the paper.

The exponent polytope of Lemma 2.1, Lemma 3.4 and all later analytic bottlenecks remain open. V95 is not a completed proof of Lemma 2.4, let alone Theorem 1.1. There are 22 new theorem candidates, eight definitions and 448 source lines across three modules. No new explicit axiom or `sorry`/`admit` tactic was detected in these files. All V95 proof bodies are **uncompiled candidates**. The authoring environment has neither Lean nor Lake, and an attempted GitHub access failed DNS resolution. Static archive and import checks cannot detect failed tactic elaboration, invalid Mathlib names or mismatched types. `lake build` and an axiom audit are required before any verification claim. The original theorem targets and earlier mathematical modules are preserved unchanged; only aggregate imports/checks and README were updated.

## V96 — spatial tiling and scaled marginal cancellation (Lemma 2.4, p. 5)

The new native modules use the same original kernel and shifted dyadic lattices as V95.

- `Native/OuterKernelCells.lean`: chooses a cell with the center in its middle third via the integer part of `x/r` and the three grid offsets. For a translate of the original W, all four progression coordinates are within `a*(U+3*V)` of `a*m`, when the two derivative-jet support radii are U and V. Taking `D >= 6*(U+3*V)` and `r=D*a` gives margin `c0=1/6`. The multiplicity candidate bounds the cardinality of any finite family assigned to one cell by `D+1`. `outerRescaledKernel` is `D*W(x/a-m,t/a)`, so its normalization is exactly `r^(-1)*w_I = a^(-1)*W`.
- `Native/OuterPartition.lean`: chooses `omega(X)=chi(X)-chi(X-1)` for a step chi that is zero for X<=0 and one for X>=1, with all higher jets zero on both tails. Exact telescoping proves the sum of translates is one and the sums of every higher derivative jet are zero. The explicit window `m0=floor(X)-2, N=4` contains every nonzero translate. Thus `outer_kernel_spatial_sum_from_step` replaces the four independent partition-sum premises with the two step-tail premises. Step existence and Gevrey estimates are NOT proved here.
- `Native/OuterRescaledCancellation.lean`: uses the original directional primitives composed with `t/a`, multiplied by `D*a`, to prove integrability and zero integral for every rescaled progression marginal, conditional on the derivative and support properties of the original jets.

These are mathematical proof candidates, not verified results. No new finite proxy or explicit axiom is introduced. All previous mathematical source files are preserved.

### Remaining obligations after V96

| Target | Remaining work |
|---|---|
| Lemma 2.1 | Full exponent polytope and vector-valued version |
| Lemma 2.4 (first implication) | Kernel verification of the V92–V94 chain |
| Lemma 2.4 (second implication) | Gevrey step and odd phi construction; derivative bounds after rescaling; finite spatial/scale summation and uniform window estimate; maximal L3 theorem; integration and compact truncations; verify V95–V96 chain |
| Lemma 3.4 | Construct complete stopping/row compression on actual column system |
| Lemma 4.3 | Quantitative Weyl alternative |
| Theorem 4.7 | Concrete degree-two nilmanifold and LSS theorem |
| Sections 5–6 | Full adaptive localization |
| Lemmas 7.1–7.2 | Weighted maximal and short-block estimates |
| Proposition 8.9 | Unconditional side energy from localization |
| Lemma 9.1 | Full sparse-count estimate |
| Propositions 9.2–9.3 | Joint counting and powered core estimates |
| Section 10 | Derive Proposition 2.3 without unproved paper-specific premises |
| Theorem 1.1 | Unconditional exact main theorem, including bounded extension |

A build was not possible in this environment: neither `lean` nor `lake` is installed, and GitHub DNS resolution failed. Static import and archive checks are not a substitute for elaboration or kernel verification. No claim of complete formalization is made.

## V99 — exact local norm endpoints and actual row decomposition

Existing modules are extended in place; no new files or proxy targets are added.

- `Native/LocalNormBridge.lean`: `v99_ae_restrict_of_cell`, `v99_absolute_congr_cell`, `v99_esssup_clip`, `v99_local_mixed_upper`, `v99_local_zero_norm`, and `v99_lemma21_scalar` form a candidate for the full existing `V41Lemma21Scalar` target for positive fixed interior margin. The proof uses cell-supported a.e. invariance, clipping measurable representatives in infinite-exponent slots, the reciprocal-exponent moment argument, zero slots first and infinite norms second. `v99_lemma21_vector` transfers it to heterogeneous normed value spaces by taking norms. None of these is kernel-certified.
- `Native/OuterConcreteWindow.lean`: `v99_compact_tests_of_concrete_windows` and `v99_full_main_of_concrete_windows` use the explicit scale-window convergence with nonzero coefficient 6 to derive the bounded extension conditional on the uniform window estimate. Gevrey estimates and the derivation of the uniform window bound from Theorem 2.2 are still open.
- `PaperProofs/PaperV98CompressionColumnEnergy.lean`: `v99_restrict_nested`, `v99_row_root_locality`, `v99_actual_row_decomposition` identify the actual local row as its last-anchor row plus the coefficient-difference synthesis in the attempt root. The paper's local refit representations and coefficient-motion bounds are explicit premises, not claimed to be constructed here. This is the row decomposition immediately before the error bound on p.12, not the entire Lemma 3.4.

The main theorem and Sections 4–10 are not closed by these changes. The pinned Lean and Lake executables were not available during authoring; all new proof bodies are uncompiled candidates, and tactic/API issues may remain. `#print axioms` commands are requested in the aggregate entrypoint but have not been executed. Do not interpret successful static checks as Lean certification. Build with the pinned toolchain and use the resulting errors to repair these candidates before asserting theorem completion. No new paper-specific axiom or `sorry`/`admit` tactic is intentionally introduced.

## V100 — finite three-grid summation and actual attempt row bound

V100 extends the existing V99 modules in place, retaining the original theorem targets.

- `Native/OuterConcreteWindow.lean`: `v100_finite_fibre_bound` selects a maximizing representative for each finite fibre, including the empty-family case. `v100_one_grid_translate_bound` uses the concrete length/center constraint to bound every fibre by 129, then applies the original `C_N` least-bound theorem to the selected admissible kernels. `v100_translate_local_identity` supplies the exact normalization of a translate. `v100_three_grid_translate_bound` chooses the three-grid assignment from V98, derives support and all four cancellations, and obtains the bound `387 * (C_N * maximalIntegral)` for finite translate families in a fixed depth range. The all-order regularity and quantitative derivative estimate is still a premise; the full scale integral, compact truncation bridge and maximal-function L3 estimate are not derived. In particular this is not yet a proof of the second implication in Lemma 2.4.
- `PaperProofs/PaperV98CompressionColumnEnergy.lean`: `v100_attempt_actual_rows` combines V99's actual row decomposition, V98's birth-label energy estimate and the squared triangle inequality. The resulting estimate has anchor term `2*U*‖1_R g‖^2` and coefficient-error term `2*τ^2*a^2*D^3*μ(R)`. The local refit identities, coefficient-motion bound and anchor energy from the nested stopping projections remain premises; construction and logarithmic summation are not completed.

All five declarations are **uncompiled proof candidates**. Lean and Lake were absent from PATH and no local toolchain was found during inspection. The new axiom checks are included but have not run. This iteration does not claim verification of Lemma 2.1 or proof of Theorem 1.1. Sections 4–10 are unchanged. No intentionally admitted proof or explicit axiom was added. The next priorities remain kernel compilation, all-order Gevrey estimates, integration of the finite three-grid bound into the paired scale windows, construction of actual anchor partitions, and the later analytical dependencies.


## V110.1 — Actual local coefficients and recursive restart paths (Lemma 3.4)

The existing compression module is extended in place; no new source files or theorem targets replace the paper's originals. This release adds 25 theorem candidates and 8 definitions.

- `v1101LocalProduct` constructs the noncommuting ordered product on the true ambient Bochner L² space. `v1101LocalCoeff` chooses actual last-layer projection coefficients and zeros unselected labels. `v1101_private_coeff_unique` proves candidate uniqueness on positive-mass cells using their private coordinates.
- `v1101_stage_product_ae` and `v1101_stage_actual_synthesis` derive the a.e. stage-product synthesis from the disjoint local refits. The coefficient field `v1101ActualCoeff` is Euclidean, not the sup norm on functions. The stage rule uses that field rather than an arbitrary coefficient input.
- `v1101_actual_restart_budget` connects the actual synthesis increments and all T strict first-motion transitions to the nested-prefix variation theorem. For m=k+1, its candidate factor is E=m² L_T^(2(m-1)) (4 D^5)^2 / [T (D^(-1) tau)^2]. The root restriction is applied to the representative before forming the products. `v1101_restart_factor_half` proves the numerical half-contraction conditional on the specified logarithmic envelope and cutoff; the concrete cutoff instantiation remains to be integrated.
- `v1101_coeff_root_invariant` derives invariance of the coefficient field on a positive-mass subcell under input restriction to an enclosing root. `v1101AttemptPath` records successive active restart roots and returns `none` at termination; `v1101_attempt_path_terminates` bounds the path length. `v1101_attempt_path_cell`, `v1101_owner_generation`, and `v1101_eligible_cell_constant` develop whole-cell coherence and deepest-generation row ownership.

Remaining for Lemma 3.4: instantiate the anchor terminal predicate using the concrete size-segment cuts, connect all root-specific stage products and coefficients to the actual nested restart tree, derive the per-attempt anchor-row/error-row estimate with its owner family, sum disjoint restart lengths and energies across that tree, and obtain the full logarithmic compression theorem (including complements and integration of compositions). The numerical logarithmic-envelope hypothesis must be discharged. No full Lemma 3.4 proof or later paper theorem is claimed.

Validation: the source build command `bash verify.sh build` stops with `BLOCKED: install elan ... first.` GitHub DNS resolution failed. All new declarations and requested axiom checks are uncompiled. An independent finite complex-column Python model tested 1,093 local/global stage products, 744 local coefficient and root-restriction identities, 496 active restart transitions, 7,216 whole-cell root checks, 11,904 row-owner checks, and 384 finite terminations (21,837 checks in total). These are model tests, not Lean proofs or tests of the actual Lean executable. The pinned toolchain, original strict verification gate and all prior mathematical targets are retained.


## V111 — Actual restart packing and owner-row estimates (Lemma 3.4, pp. 11–13)

The existing compression module is extended in place. New theorem candidates: 22. New definitions: 2.

- `v111AttemptPiece`, `v111AttemptLevel`: construct the finite generation families from the optional restart paths. Whole-cell coherence, measurability, disjointness and the exact next-generation union are derived. `v111_attempt_integral_packing` proves the resulting global bound for an arbitrary nonnegative integrable density.
- `v111_stage_coeff_congr` and `v111_actual_piece_contract`: compare coefficients on descendants for a root-restricted input against the original representative; apply the V110.1 candidate for the actual local contraction on the same recursively constructed pieces. `v111_actual_segment_packing` obtains the length and restricted representative-energy budgets with factor 2, conditional on a positive segment average, the quantitative half-contraction inequality and the explicit geometric/column hypotheses.
- `v111_owned_row_last_anchor` obtains the last stage index and coefficient-motion bound from the deepest eligible attempt for retained rows. `v111_actual_attempt_rows` obtains an actual row estimate by applying the nested-prefix bound and the synthesis identities. Its input includes the row-cell containment, retained-stage condition, birth support, column and Bessel hypotheses. The global error columns are extended by zero from their birth sets, not the raw private-coordinate columns.
- `v111_segment_rows_of_packing` and `v111_global_square_bound` supply the final summation bridges. The latter still takes the segment row costs and stopping-average/representative budgets as premises. They do not yet constitute a theorem with the exact original Lemma 3.4 hypotheses.

Remaining: instantiate the terminal predicate with the V109.2 size cuts, handle zero-average roots, join the actual owner subfamilies to the per-attempt bound and the actual packing budgets, apply the first-layer moment identities for the original input, derive the numerical logarithmic cutoff envelope, and prove the empty-product, complement and integrated-composition extensions. The external LSS and later paper dependencies remain unresolved.

Independent Python geometry model: seed 111, 180 randomly generated binary trees of depths 3–8. Checked 20,924 active transitions, 14,976 terminations, 3,648 whole-cell pieces, 1,186 disjoint levels, 1,186 child-union identities, 2,372 weighted partition identities, 232 geometric packing inequalities (when maximum local contraction <1), and 89,740 last-anchor bounds. Total 134,264 assertions. These are tests of a finite independent model, not Lean execution or evidence of kernel certification.

Build attempt: `bash verify.sh build` stopped with `BLOCKED: install elan ... first.` GitHub DNS resolution also failed. No axiom audit ran. The exact original main theorem gate remains untouched.


## V111.1 — Integration of the projection-only compression argument

New theorem candidates: 15. New definitions: 1. All additions extend the existing compression module; no new module is created.

- `v1111Terminal` derives the terminal predicate from the actual last size-root index. `v1111_retained_nonterminal` identifies retained rows and their intervening ancestors.
- `v1111_actual_segment_rows` chooses a deepest eligible owner for each row and uses the actual row subtype, coefficient invariance, and the two recursive restart packing budgets. `v1111_selected_segment_rows` instantiates the spatial representative and first-layer moments; the zero-average case has zero product, rather than requiring a positive average.
- `v1111_selected_average_budget` converts the measured path energy estimate to the sum over actual selected roots. `v1111_measured_compression` combines it with the representative-energy estimate and the owner subfamily bounds.
- `v1111_exists_cutoff` chooses `T = 2^(128*(m+1)^2*ceil(log_2(2*D*(m+1))))` and targets the half-contraction bound. `v1111_measured_log_compression` eliminates the separate cutoff premise. `v1111_real_log_compression` specializes the measured tree to real dyadic subdivisions of a half-open root interval. `v1111_empty_product` follows directly from the row Bessel hypothesis.

For m>=1 put L=128*(m+1)^2*(log(2*D*(m+1))/log(2)+1)+2. The intended squared bound is `[4*L^(2*m)*(8/D^2+3+7*log(D)/log(2))+(64/3)/D^17]*||z||^2`. This depends neither on tree depth nor the total number of labels. It targets the projection-only portion of Lemma 3.4 under the explicit column, inherited-mask and row hypotheses.

Remaining: compile and repair all dependencies, compare the real-wrapper hypotheses with the paper's exact formulation (including arbitrary finite subtrees), derive the uniform C(m+1)^C log(2D)^(C(m+1)) display, and extend to complements and finite-measure integrated compositions. Later sections and the strict main-theorem gate are unchanged. No kernel-verified Lemma 3.4 or unconditional Theorem 1.1 is claimed.

Independent Python model checks (seed 1111): 1000 numerical cutoff parameter cases using log-domain arithmetic; 90,394 last-root checks; 90,394 retained-average checks; 200 stopping-energy checks on random finite dyadic trees with zero leaves allowed. These are independent mathematical sanity checks, not execution of Lean code. `bash -n verify.sh` succeeded; `bash verify.sh build` stopped before compilation because Elan is absent. Requested axiom audits were not run.

## V111.2 — Ordered complements, integrated row compositions, and paper-shaped constant

Base: V111.1. New source candidates are added in the existing compression module. No theorem below is kernel-certified in this environment.

- `v1112PureWord` and `v1112MixedWord` retain ordered composition (outermost factor first, tail applied first). The Bool flag chooses `1-P` when true. `v1112_mixed_of_pure` bounds the row energy by `4^m K`, assuming the common squared bound `K` for pure words of length at most `m`. This is a noncommutative expansion argument, not an assumption that all projections commute.
- `v1112WordIndex`, `v1112_prefix_congr`, `v1112_pure_local` connect each pure word to V111.1's actual ordered local column products. `v1112_real_mixed_compression` reindexes the masks into `v1111_real_log_compression`; the original Bessel row condition, inherited masks and birth-path budget are retained. The empty word uses the row contraction. The uniform squared envelope is `U(D,m)=1+sum_{k=1}^m S(D,k)`, where `S` is V111.1's explicit squared constant. The bound is `4^m U(D,m)||z||²`.
- The original PDF p.10 states `(C(m+1)^C log(2D))^(C(m+1))`, with the exponent on the ENTIRE parenthesized base. The text extraction alone obscures this grouping. `v1112_base_bounds`, `v1112_paper_square_envelope`, `v1112_paper_norm_bound` target `4^m U(D,m) <= A(D,m)^(4(m+1))` for `A(D,m)=2048(m+1)^3 log(2D)`. `v1112_real_paper_compression` gives the norm constant `A(D,m)^(2(m+1))`, which is within the actual paper's form, with a larger common absolute C. No claim of a polynomial-only prefactor in m is made.
- `v1112_integrated_rows` establishes the candidate squared norm estimate for Bochner integrals of heterogeneous row components via Cauchy--Schwarz, without a row-count cost. `v1112_finite_measure_rows` specializes to a positive finite measure, whose total variation is its mass. `v1112_weighted_rows` handles a complex scalar density relative to a positive control measure, with cost `integral |a|`. A general signed/complex measure's polar-density representation and the interchange between operator-valued integrals and rows are not formalized here; componentwise Bochner integrability is explicit. No use of undefined integrals is intended.

Exact statement audit: the paper permits arbitrary finite dyadic subtrees; the V111.1/V111.2 real wrapper works on the complete dyadic subdivision of a half-open root to a finite horizon. Extending inherited masks to missing descendants (and proving that the selected rows and local products are unchanged), extending birth-supported scalar columns off their birth cells to discharge the ambient MemLp premise, and passing from a fixed positive control measure/density to general finite variation measures remain formal bridges. The real wrapper still uses globally indexed masks and the full-root `MemLp` premise. The private amplitude in code is the paper's square-root private coefficient. A kernel check of all accumulated candidates is still necessary before claiming Lemma 3.4. Sections 4–10 and the unconditional main theorem remain open. No source target or verification gate has been weakened.

Independent finite model checks (seed 1112): 483 noncommuting ordered complement expansion identities; 160 row-square bounds using the maximum over pure words; 500 weighted complex row-average estimates; 1500 scalar-envelope checks using log-domain arithmetic (2643 checks total). These tests are not Lean execution. `bash -n verify.sh` succeeded; `bash verify.sh build` stopped at the existing Elan preflight. Axiom requests have not been executed. Three files modified; no added or removed files.

## V111.3 — finite subtree and measure bridges (partial)

Base V111.2. The existing compression module now defines `v1113ExtendMask`: at any cell take the union of the original masks of its retained ancestors, including itself if retained. `v1113_extend_mem`, `v1113_extend_inherit`, `v1113_extend_agrees` and `v1113_extend_birth` target membership, inheritance, preservation on the original subtree, and birth containment. `v1113_subtree_compression` applies the V111.2 real mixed-word theorem to these completed masks and rewrites the row masks back to the original ones. The ambient MemLp hypothesis remains in this wrapper. `v1113ExtendPhysical` zero-extends the physical coordinate only; the private coordinate remains constant. `v1113_extended_private_memLp` derives ambient square integrability for this extension given measurability, the birth-cell bound and the private amplitude cap. It has not yet been integrated into the subtree wrapper. `v1113_birth_memLp` and `v1113_birth_restrict` give the corresponding birth-supported vector extension and cell-restriction identities. `v1113_polar_rows` derives the total mass bound under a unit-modulus density relative to a positive finite control measure; the existence of the density for an arbitrary complex measure is not proved. `v1113_integrated_row_maps` targets interchange of continuous linear row maps with Bochner integrals. These are uncompiled proof candidates, not a completed or kernel-certified Lemma 3.4.

## V112 — quantitative Weyl alternative (advanced partial, not a full proof)

Source: paper Lemma 4.3, pp.16–18. New components in `PaperWeylReturns`, `PaperWeylSubspace` and `PaperV53WeylIntegral` use the actual bilinear return pairing, rather than adding another finite proxy target.

- `v112ReturnPair` is Ω(h,m) evaluated on z: `2*B z h + C (V z) (V h) - (C (V z) m - C m (V z))`. `v112_return_pair_skew`, `v112_short_return_skew_zero` and `v112_actual_return_span` connect the antisymmetrization and integral obstruction to isotropy of the real span of short return lattice directions. Small return pairings and integrality remain explicit. `v112_small_pair` obtains a small pairing from a continuous-linear functional norm bound.
- `v112_geometric_minimum_gap` constructs an empty gap among the d+1 geometric intervals using only the d successive minima and a finite pigeonhole argument. `v112_product_to_individual` is the scalar step converting a product upper bound and opposite-minimum lower bounds into an individual upper bound; it does not prove Minkowski's theorem or polar transference.
- `v112_floor_bin` constructs actual torus bins using integer floors. `v112_sampled_torus_return` uses M+1 samples with M>=q^d to produce a t in [b/M,b] and an integer vector m with coordinatewise |t*v_i-m_i|<=1/q. No upper bound on v is assumed. The geometric scaling from these sampled returns into the selected lattice body still needs integration.
- `v112EffectivePair`, `v112_effective_return_identity`, `v112_effective_return_bound` isolate the precise effective quadratic pairing and its two slow correction terms. `v112_sample_column_bound` removes the sampling factor t with the lower bound b/M. These are conditional on the actual fast/slow splitting and slow estimates.
- `v112FourierSample`, `v112_fourier_error`, `v112_fourier_lipschitz` give actual Fourier-integral norm perturbation and the first-moment Lipschitz estimate for unit characters under the stated integrability and character-difference hypotheses. The chart-specific L1 translation error, Haar translation covariance, the concrete Plancherel and ball-volume bounds, and their quantitative assembly remain open.

Remaining for Lemma 4.3: construct the quantitative short-return threshold for the actual Gevrey chart; prove the lattice/polar successive-minima transference and the determinant-volume argument; construct the bounded-height rational orthogonal projector and prove the slow V bound; combine the actual sampled returns and effective quadratic estimates to bound Lambda* with the required quasipolynomial dependence; formulate and prove the exact full analytic Lemma 4.3 target (the original catalog entry remains a finite model). Handle d=0 within that exact statement. Do not treat the new conditional estimates as the entire Weyl alternative. V113 (LSS) and later milestones remain open. The strict unconditional main-theorem gate is unchanged.

Independent exact-arithmetic Python checks (seed 112): 4,948 retained masks, 8,100 inheritance checks, 45,617 birth containments, 500 minimum gaps, 300 sample spacings, 300 torus residuals, 500 effective quadratic identities and 500 return skew identities (60,765 checks). These are finite mathematical model checks, not Lean compilation. The pinned toolchain is absent; the build preflight reported missing Elan. New proof bodies and requested axiom audits are uncompiled. No claim of kernel certification is made.

## V113 — analytic return covariance and source audit (partial)

See [V113 progress and remaining obligations](docs/V113_PROGRESS.md). Seven uncompiled proof candidates connect the physical error to the Fourier recurrence, bound scalar cutoff and finite overlap errors, and establish auxiliary packing choices. Catalog paths are migrated to actual source paths. Static source audit and independent model tests pass; the kernel build remains blocked by the absent pinned toolchain. No claim of full Lemma 4.3, paper formalization, or main theorem is made. The previous file-count restrictions are no longer imposed.

## V114 — corrected height bins and exceptional block estimate (uncompiled)

See [V114 progress](docs/V114_PROGRESS.md). The actual rational-evaluation counterexample to a hypothetical dimension-free annulus bound (not the printed Lemma 3.5(2)) is now represented by a source proof candidate, along with corrected quantitative scalar and vector bounds and a packet-based exceptional-block count for Lemma 8.2. The existing V31–V36 results are preserved. The hypothetical dimension-free annulus-width term is false; the original PDF does not assert it, and no literal full-paper certification is claimed. Static and arithmetic checks pass; the Lean kernel remains unavailable.

## V115 — chart translation and uniform Fourier return threshold (uncompiled)

See [V115 progress](docs/V115_PROGRESS.md). The new modules give source candidates for the actual complex phase, lattice integrality, shifted chart sums, local cutoff errors, support residual control, and a uniform Fourier return error threshold under explicit analytic hypotheses. The complete Lemma 4.3 remains open, as do the external inverse theorem and the later main-theorem dependencies. Independent model checks and the static audit pass; kernel compilation is blocked. No exact paper result is newly marked certified.

## V116 — concrete chart support and sparse progression data (uncompiled)

See [V116 progress](docs/V116_PROGRESS.md). This code-first release adds actual lattice-summed chart atoms and their local support estimates, and concrete real-frequency hypotheses for Lemma 9.1 with initial pair-mass bounds and a conditional powered-count bridge. The sparse-density saving itself remains open. Static checks pass; no kernel verification has occurred, and the main theorem gate remains unchanged.

## V117 — counting blocks and colored progressions (uncompiled)

See [V117 progress](docs/V117_PROGRESS.md). The code-first release instantiates the greedy sparse blocks and builds the actual colored progression graph with pair multiplicity, annular witnesses and four-edge cancellation. The full sparse-density theorem and the main theorem are still open. No new kernel certification is claimed.

## V118–V122 — sparse counting proof development (uncompiled)

See [V122 progress and remaining dependencies](docs/V122_PROGRESS.md). Five new modules contain 29 source proof candidates: finite difference packing, residual/future-cover bookkeeping, actual finite-sumset minimal-growth and iteration arguments, slab counting and separation, and the final sparse-mass exponent optimization under the explicit geometric premise. The exact sparse-density theorem remains open. Static and independent model checks pass; kernel compilation is blocked. The main-theorem gate is unchanged.

## V123–V131 development snapshot

See [V131 progress and exact open obligations](docs/V131_PROGRESS.md).
The seven new Section 9 modules implement source-level candidates for grid rounding, residual data, range accounting, finite neighborhoods, additive packing, output geometry and final conditional accounting. The uniform geometry goal, complete sparse-density theorem and full paper remain open. No kernel verification has been performed for this snapshot. Both previous file-count constraints remain removed.

```bash
python3 scripts/test_v131_models.py
python3 scripts/audit_source.py
bash verify.sh build
```

## V132–V146 partial integration snapshot

See [the exact progress and remaining obligations](docs/V146_PARTIAL_PROGRESS.md).
This release integrates several finite constructions in Lemma 9.1 but does not prove the uniform geometry goal or close Lemma 9.1, Propositions 9.2–9.3, or the main theorem. All added proof bodies remain uncompiled.

```bash
python3 scripts/audit_source.py
python3 scripts/test_v146_partial_models.py
bash verify.sh build
```

## V147–V149 partial integration snapshot

See [V149 progress and exact remaining obligations](docs/V149_PROGRESS.md).
This release connects the common-grid transport, finite difference covers and separated scale-selection arguments to the existing Section 9 source. The exact Lemma 9.1 and the main theorem remain open. Proof candidates are uncompiled; the original theorem goal is unchanged.

```bash
python3 scripts/audit_source.py
python3 scripts/test_v149_models.py
bash verify.sh build
```

## V150–V151 partial integration

See [V151 progress and unresolved proof obligations](docs/V151_PROGRESS.md). This snapshot includes V147–V149 grid transport and scale selection, plus actual occurrence classification, uncovered-mass accounting, and local slab coordinate bounds. It is not a completed proof of Lemma 9.1 or of Theorem 1.1.

## V200 partial — global accounting and verification contracts

See [V200 progress](docs/V200_PROGRESS.md). This source development integrates actual occurrence accounting in Section 9, corrects the counting-block direction, instantiates finite-neighborhood width/anchor-reserve candidates, and strengthens the uniformity of the external LSS interface. It also adds a fresh-process axiom audit for the explicitly requested declarations. The mathematical and kernel gates remain open.

```bash
python3 scripts/audit_source.py
python3 scripts/test_v200_models.py
bash scripts/verify_requested_axioms.sh
bash verify.sh verify
```

## V201 partial — actual slab and birth-supported columns

See [V201 progress](docs/V201_PROGRESS.md). This release derives local fiber covers and translated-output collision exclusion from actual finite neighborhoods and supplies the fully birth-supported augmented-column construction. Uniform geometry, other major mathematical dependencies and kernel verification remain open.

```bash
python3 scripts/audit_source.py
python3 scripts/test_v201_models.py
bash verify.sh build
bash scripts/verify_requested_axioms.sh
```

## V202 partial — uniform reserves and local combination count

See [V202 progress](docs/V202_PROGRESS.md). Corrects the transcription of the seventh power of the cover budget on p.87; develops uniform finite-neighborhood reserves, actual per-role growth, local slab counting and future-key restrictions. The uniform geometric theorem, full paper and kernel verification remain incomplete.

### V229 — Section 2 statement-to-proof connections

This cumulative source revision adds five manuscript-facing proof candidates in
`OpenAI086/PaperTargets/ExactStatements.lean`, without creating a new Lean module.

* `v229_lemma21_vector` chooses the constant before the value spaces, then
  applies the existing scalar local estimate to the complex embeddings of the
  pointwise norms. The reciprocal-exponent polytope and extended-real norm
  cases are inherited from `Native.v99_lemma21_scalar`.
* `v229_CN_regularized_spec` gives the defining local estimate with
  `C_N + ε` for every `ε > 0`, including the infinite maximal-integral case.
  The exact finite-denominator estimate remains `Native.CN_spec_finite_native`.
* `v229_uniform_local_iff` connects the infimum-based Theorem 2.2 target to
  the actual uniform local inequality over finite collections; the forward
  implication uses a harmless positive slack of one.
* `v229_normalized_implies_uniform` and `v229_uniform_implies_main` connect
  the two implications of Lemma 2.4 at the manuscript-facing targets.

These are source candidates until the pinned Lean/Mathlib build and axiom
checks succeed. The regularized specification does not claim attainment of
`C_N` when the maximal integral is infinite. Proposition 2.3 remains open;
Theorem 2.2 and Theorem 1.1 are not established unconditionally. The earlier
V226 compiler blocker and V227/V228 outstanding obligations remain unchanged.
Run `python3 scripts/verify_v226.py --bootstrap` to verify the cumulative code.

### V230 — Lemmas 3.1–3.3 (uncompiled proof candidates)

The existing `v228_lemma31_candidate` represents both length and cost packing.
Lemma 3.2 now has candidates for an arbitrary active subset of a finite global
label set: synthesis, actual L² membership, D^5 normalized projection bound,
unique zero-extended coefficients, and the scalar residual moment on active
labels. Only the active cardinality is bounded by D; the ambient dimension
is unrestricted. The new proofs reuse the V109 cut-mask and actual Bochner
projection estimates. Lemma 3.3 reuses `v43_lemma33`, with both conclusions
and the exact binary envelope, for actual nested orthogonal projections.

No Lean compilation or axiom verification has been obtained in this environment.
V226 remains blocked, and none of these candidates is certified. V231 should
connect the actual active masks and inherited projections to Lemma 3.4, rather
than introduce additional standalone model variants.


## V231 — Birth-local compression and integration (Lemma 3.4)

The existing `v212_subtree_birth_compression` already supplies a candidate for the actual pointwise mixed-word bound on retained dyadic cells, with birth-supported columns, ordinary Lebesgue L², no ambient label-count bound, and the explicit constant `(2048 * (m+1)^3 * log(2D))^(2*(m+1))`. V231 reuses that chain rather than rebuilding the stopping argument. `v231_compression_constant_mono` extends the same envelope to shorter words (omitted identity factors). `v231BirthWord` names the actual local mixed composition, and `v231_integrated_birth_compression` derives the averaged row bound using V212 and the weighted Bochner row estimate, not an assumed pointwise row bound. Mask families and word lengths may vary with the integration parameter, with the same column budget and maximum word length. The cost is the integral of the absolute complex density against a positive control measure. The theorem assumes integrability of the input words after weighting and of the row images; the latter is automatic mathematically for continuous linear rows but is explicit in the candidate. For a finite positive measure, the density is 1, and for a polar representation the density has modulus 1. Existence of a polar representation for an arbitrary complex measure is not established here.

All new and reused Lean proof scripts remain uncompiled until the pinned toolchain and Mathlib build are available. The static inventory now links Lemma 3.4 to these proof candidates, not to a verified certificate. V231 is not marked complete; check the entire V212 dependency chain, the exact finite-measure interface and the original hypotheses before certification. No new Lean module, custom axiom or altered theorem target is introduced.

## V232 review — closing existing obligations (no new milestone)

The chronological cutoff no longer assumes integrability of the whole terminal remainder: `v232_remainder_integrable` derives it from the original integrand and finite pair integrands using the exact expansion. `v225_actual_cutoff` and `v225_cutoff_data` now omit this redundant premise. The five terminal contributions are actual real-line local forms (all residuals or one full fit and three residuals). The new exact regrouping, cost bound and squeeze-limit candidates show that a common error e tending to zero on a fixed finite tree yields terminal cost at most `5*e*sum_I |I|`, hence convergence. The per-form integrability and decay still need to be derived from Section 5; the leading 12-level cost and uniform later tuple estimates still need Sections 5–10. No proof of V219ExpansionInput, Proposition 2.3 or Theorem 2.2 is claimed.

The V231 averaging candidate now derives row-image integrability via continuity of the row maps instead of accepting it as an extra premise. The general complex-measure polar representation remains open. The mathematical verification of Lemmas 2.4 and 3.1–3.5 remains blocked pending the pinned Lean/Mathlib build. Run `python3 scripts/verify_v226.py --bootstrap` and retain the build and requested-axiom logs. The new exact-integer test is only a regression check of the algebraic regrouping, not a kernel certificate.

## V233 — Finite atomic and polar-density compression (Lemma 3.4)

The supplied manuscript (pp. 9–13) requires a logarithmic bound for
actual local mixed projection products, with the total variation cost
for integration against a fixed finite measure. Four source candidates
have been added to `Section03_Compression/LocalBirthBridge.lean`:

* `v233_atomic_rows`: finite heterogeneous row-space triangle inequality
  for arbitrary complex masses; no dependence on the number of rows.
* `v233_atomic_birth_compression`: derives the finite weighted sum bound
  using actual V212 birth-local mixed projection products, not an assumed
  pointwise compression bound. Word length may vary up to the common m.
* `v233_polar_mass`: exact equality between the integral of the modulus
  of an a.e. unit density and the finite positive control measure's mass.
* `v233_polar_birth_compression`: specializes V231 to that polar-density
  representation, retaining the same logarithmic envelope and hypotheses.

The finite atomic statement also applies to a simple family constant on
finitely many measurable partition pieces, by taking their complex masses;
its sum of moduli is at most the total variation of the original measure.
The abstract representation theorem for an arbitrary complex measure and
its connection to a native Mathlib complex-measure integration API have NOT
been formalized. Neither the prior V212 chain nor these candidates has been
kernel-checked in this environment. No manuscript item is promoted to
certified. The original paper's p. 13 Lemma 3.5(2) parentheses were confirmed;
no weakening of its target or of Theorem 1.1 is introduced.

Run `python3 scripts/verify_v226.py --bootstrap` in a network-enabled
Lean environment. The V233 regression is exact rational arithmetic only;
it is not a verification of any Lean declaration. The new declarations
are included in the requested-axiom audit.

## V235 — Finite-measure compression, focused verification, Weyl coordinates

This is a continuation of V233 on the existing source modules; it does not
replace the pinned toolchain or create a second proof hierarchy.

### V233.1 (Lemma 3.4, pp. 9–13)

- `v2331_partition_birth_compression` uses the actual V233 finite word
  family, with a variation upper bound on the moduli of the partition masses.
- `v2331_atomic_row_limit` allows the finite index set to vary with the
  approximation level and preserves the bound under row-wise norm convergence.
- `v2331_positive_measure_birth_compression` specializes actual V233 polar
  integration to unit density, for an arbitrary finite positive measure and
  integrable word family. No polar representation is required in this case.

These are source candidates. The construction of the polar density or the
simple-sum approximation for a general complex measure has NOT been proved.
The exact positive-measure and finite-partition forms are distinguished from
this outstanding general representation. Lemma 3.4 is not certified.

### V234 (Sections 2–3 verification)

Run `python3 scripts/verify_v226.py --bootstrap` on a network-enabled host.
After the full source build and requested-axiom audit, the pipeline now runs
`python3 scripts/audit_requested_axioms.py --sections23` separately. This
checks 24 named declarations plus four explicit target-type examples, and
writes `.verification/v234_sections23.json`. It tests the current source types
and axiom dependencies, not equivalence of all 59 manuscript items. The
normalized absorption hypothesis remains unproved. A standalone focused
check requires an already built project. The local environment lacks Lean
and Lake, so neither the full build nor this gate has passed.

### V235 (Lemma 4.3, pp. 16–18)

- `v235_effective_slow_bound`: derives the two slow-error terms from one
  skew bilinear bound, without bounding either fast vector.
- `v235_effective_coordinate`: uses actual fast/slow linear maps, isotropy
  of the fast subspace, and the lower sampled spacing to bound the unscaled
  effective quadratic pairing.
- `v235_zero_horizontal`: proves the scaling implication for the zero
  horizontal dimension, once the short-return bound is available.
- `v235_fast_residual`: derives the identity m - Pf(Vh) = -Pf(dh) and the
  contraction bound on its norm.

The geometry-of-numbers construction of the dual family (successive minima,
polar transference and volume product), its connection to the actual Fourier
return threshold, and the final complete Weyl alternative are not proved by
these additions. V236–V247 remain open milestones.

Local checks: static audit passed (357 modules, 1998 theorem/lemma source
 tokens, zero flagged tokens or missing internal imports); 16 of 59 catalog
 items individually classified, none kernel-certified by this audit. The new
 exact-rational model suite passed 18,400 assertions; cumulative V226 pipeline
 model checks: 129,482. Compilation and axiom checks blocked (no Lean/Lake).
The model checks validate finite algebraic identities and inequalities only.

## V236 — Polar transference reductions and Fourier shell estimates

Continues V235 in the existing Section 4 modules; no new Lean modules.
All nine declarations below are uncompiled candidates, not certified
manuscript statements.

### V235.1: Lemma 4.3, pp. 17–18

- `v2351_cross_volume_product`: derives a² ≤ vol(K) vol(K°) from
  the two reciprocal-determinant cross-polytope volume lower bounds.
- `v2351_transference_products`: derives individual opposite-minimum
  products ≤ A²/B from two Minkowski product bounds A and the lower
  volume-product bound B, with the opposite products ≥ 1. In the paper,
  A = 2^d and B = 4^d/(d!)², hence A²/B = (d!)².
- `v2351_dual_gap`: derives the polar radius K/(Lb) from a primal
  minimum > Lb and the transference inequality.
- `v2351_short_dual_rows`: uses actual integer rows and the polar
  pairing estimate to prove annihilation, not just smallness.

**Still open:** construction of the maximal-determinant frame and its
polar cross-polytope, geometric volume formulas, Minkowski's second
theorem for the actual convex body, lower opposite-minimum product
bound from independent lattice vectors, and construction/independence
of the full selected dual family. V235.2 (the full Weyl theorem) is not
proved. V233.1 arbitrary complex-measure representation remains open.

### V236: Lemma 4.4, pp. 19–20

- `v236_frequency_denominator`: common integer denominator for the
  actual coordinate formula sigma_N + Ps^T p/P1 + ell/P0.
- `v236_shell_decay`: the finite coefficient-counting estimate, deriving
  C D / T^q from shell count ≤ C T^p and pointwise decay D/T^(p+q).
- `v236_pool_envelope`: finite pooling at common frequency coordinates,
  bounding absolute pooled mass by the number of families times the
  uniform family envelope.
- `v236_finite_shell_tail`: explicit uniform finite geometric tail bound.
- `v236_infinite_shell_tail`: summability and infinite tail estimate
  from a nonnegative geometric majorant of ratio ≤ 1/2.

**Still open:** the actual smooth periodization and Fourier completeness,
Gevrey derivative estimates, integration by parts for chart coefficients,
integer shell-count and frequency-height estimates with the exact
quasipolynomial budgets, and the full separated expansion of Lemma 4.5.
The new results concern the summation after these estimates, rather than
assuming that the full chart expansion has already been proved.

The nine new declarations are included in the explicit requested-axiom
checks. The V228 static inventory now individually classifies Lemma 4.4.
Run `python3 scripts/test_v236_models.py` for 5,232 exact-rational model
checks (including finite shell lattice enumeration). Run
`python3 scripts/verify_v226.py --bootstrap` to attempt compilation and
kernel audit. The static and regression stages passed in the authoring
environment; the full pipeline stopped with exit code 2 because Lean and
Lake are unavailable. Neither the theorem nor the manuscript is certified.

## V236.1–V236.3 — Actual periodization, Fourier integration by parts, and progression phase separation

Continues V236 in `Section04_QuadraticCharts/ExactPhaseSplitting.lean`.
No new Lean module is introduced. The thirteen new theorem declarations
are proof-script candidates; compilation and kernel checks remain blocked.

### V236.1 — Residue periodization (Lemma 4.4, p. 19)

- `v2361Periodization` defines the lattice sum over `a + P Z^d`, retaining
  the independent slow variable in the summand.
- `v2361_periodic_shift` proves exact horizontal periodicity by reindexing
  the entire integer lattice with a translation equivalence.
- `v2361_local_finite` proves that an unrestricted lattice sum with fixed
  box support is represented by a single finite sum on each unit coordinate
  neighborhood, uniformly in the slow variable.
- `v2361_slow_selector` implements the exact equality cutoff after the slow
  coordinate is evaluated on the rational lattice.

Remaining: construct the full smooth periodized amplitude with its Gevrey
bounds, verify smoothness across all residue classes and periodic seams,
and prove the exact multidimensional Fourier completeness identity.

### V236.2 — Actual Fourier integrals (Lemma 4.4, pp. 19–20)

- `v2362Mode`, `v2362Rate`, and `v2362Coeff` define the actual complex
  exponential carrier, its derivative factor, and its interval integral.
- `v2362_mode_phase`, `v2362_mode_derivative` link the carrier to the chart
  phase and give its analytic derivative.
- `v2362_fourier_ibp` uses Mathlib's interval integration-by-parts theorem
  and equal endpoint values, not a recurrence supplied as an assumption.
- `v2362_fourier_iterated` iterates the identity for a periodic derivative
  chain with derivative and interval-integrability hypotheses.
- `v2362_fourier_decay`, `v2362_coeff_sup`, `v2362_fourier_decay_sup` derive
  the nonzero-mode inverse-power estimate from the derivative supremum
  bound on the unit interval.

Remaining: derive the periodic derivative chain and its quantitative
Gevrey bound for the actual constructed chart amplitude; transfer the
coordinate result to multidimensional Fourier coefficients using Fubini;
prove completeness and the precise pooled quasipolynomial budget.
The public Mathlib API documentation was inspected for the interval IBP
and complex-to-real derivative interfaces, but these APIs have not been
checked against the repository's exact pinned toolchain by compilation.

### V236.3 — Progression separation (Lemma 4.5, pp. 20–21)

- `v2363_horizontal_separation` gives the chart-phase cancellation for a
  coordinate pair with the actual progression weights and integer-lift
  corrections; the scalar identity holds even for arbitrary real lifts.
- `v2363_linear_separation` transfers the remaining linear phase into the
  two remaining progression slots.
- `v2363_pure_phase_product` establishes the exact three-factor ordinary
  quadratic/linear phase separation (the zero-horizontal-dimension case).

Remaining: assemble the general matrix phase and all lattice lifts into
actual atoms, construct the smooth periodic coupled amplitude, prove its
absolute Fourier expansion, combine the two selected atoms, and track
uniform shell coefficient masses and complexity. The full Lemma 4.5
and Lemma 4.6 are not asserted as proved.

### Verification

Run `python3 scripts/test_v2361_models.py` for 5,200 exact model checks:
400 residue reindexing, 400 local support, 400 equality selector, 3,600
phase identities, and 400 Gaussian-integer trigonometric-polynomial
coefficient checks. These tests do not verify integration by parts for
arbitrary functions or certify Lean proofs. The cumulative gate
`python3 scripts/verify_v226.py` passed every static/model stage and
returned exit code 2 because Lean/Lake are unavailable. The source audit
reports 357 modules (including root modules), 2,020 theorem/lemma source
tokens, 59 mapped items, zero flagged placeholder tokens, zero missing
internal imports, zero cycles and zero unreachable modules. Eighteen
manuscript items are individually classified, none certified by this
static inventory. No arbitrary complex-measure representation, full
Weyl alternative, unconditional absorption, or unconditional main theorem
is claimed. V226 remains mandatory before promoting any proof candidate.

## V236.4–V236.6 — Multidimensional Fourier reconstruction and truncation

This update extends the existing `Section04_QuadraticCharts/ExactPhaseSplitting.lean`
without adding modules. It uses Mathlib's actual multivariate Fourier series on
`UnitAddTorus` (`Mathlib.Analysis.Fourier.AddCircleMulti`) and real nonnegative
sigma-series summation (`Mathlib.Topology.Algebra.InfiniteSum.Real`). Public API
signatures were inspected, but the exact pinned revision could not be built here.

### V236.4 — Absolute summability, completeness and quantitative cutoff

- `v2364_shell_partition_summable`: transfers finite shell masses with a
  geometric envelope to summability and a bound on the entire index set via a
  bijective sigma-index partition. The partition itself is a hypothesis.
- `v2364_torus_reconstruction`, `v2364_torus_pointwise`: apply Mathlib's
  Fourier completeness theorem to the actual integral coefficients of a
  continuous finite-dimensional torus function, given absolute summability.
- `v2364_torus_truncation`: bounds the supremum norm of the omitted Fourier
  series by the omitted absolute coefficient mass.
- `v2364_torus_real_lift`: identifies the actual Fourier monomial on real
  lifts with a product of the manuscript's exponential phases.
- `v2364_chart_pullback_tail`: retains the same truncation bound after an
  arbitrary pullback into the torus, with no bound on horizontal frequencies.
- `v2364_torus_dyadic_cutoff`: combines the preceding results into a bound
  `2*M*r^K` for a cutoff with omitted shells satisfying the geometric
  envelope `M*r^(K+n)`, `0 ≤ r ≤ 1/2`.

Remaining for Lemma 4.4: construct the actual smooth periodized chart amplitude
as a continuous torus map; construct the full dyadic partition of its integer
index lattice and prove its shell cardinality estimates; derive actual
coefficient decay via multidimensional integration by parts/Fubini and Gevrey
bounds. The new completeness result does not establish these hypotheses.

### V236.5 — Coordinate phase derivatives

- `v2365_quadratic_phase_derivative`: applies the analytical chain rule to
  the actual quadratic exponential carrier.
- `v2365_quadratic_phase_derivative_bound`: bounds the first derivative by
  `(2*A*R+B)*‖v2362Rate (-1)‖` for bounded quadratic/linear coefficients and
  coordinate radius. This is not a full Gevrey bound. Iterated phase jets,
  mixed derivatives of the amplitude, and uniform periodization derivative
  estimates remain open.

### V236.6 — Product of separated expansions

- `v2366_separated_product`: exact finite two-chart product identity retaining
  the two spatial slots and time slot separately. The full infinite expansion,
  chart normalization, complexity and coefficient decay, and the L2 operator
  estimate of Lemma 4.6 are still open.

### Verification

`python3 scripts/test_v2364_models.py` passes 820 finite model cases (20 finite
lattice partitions, 300 rational coefficient tails, 300 derivative-factor
bounds, and 200 finite product identities). The tests are not proofs of Fourier
completeness or analytic differentiability. All static and finite-model stages
of `python3 scripts/verify_v226.py` passed; the pipeline exited 2 because neither
Lean nor Lake is installed. Network DNS resolution for the pinned source failed.
The repository has 357 Lean modules, 2,030 theorem/lemma source tokens, 59 mapped
manuscript items, 18 individually classified items, and no flagged source
placeholder tokens. All ten new theorem declarations are included in the
requested axiom audit; none has been kernel checked here. The unchanged
unconditional main theorem gate is still absent. No certification of the paper
is claimed. V226 remains the first verification priority.


## V236.15 — two-period derivatives and actual chart reconstruction

The V236.14–15 candidates nest the existing locally finite lattice differentiation, obtain the product lattice-count envelope, construct real lifts of coordinate slices and the Fin-indexed torus descent, and derive absolute coefficient summability, arbitrary-order shell decay and pointwise reconstruction on the central slow box. The new integrated theorem `v23615_double_chart_fourier` assumes smooth translated coordinate summands and a uniform bound on their actual iterated derivatives, not Fourier decay or summability.

Remaining: concrete Gevrey envelopes from the three cutoffs and quadratic phase, exact residue-family assembly and frequency height/pooling budgets, the zero-dimensional case, and the full exact Lemma 4.4 target. No unconditional main theorem is claimed. Run `python3 scripts/verify_v226.py --bootstrap` or append `--require-main` for the strict gate. The new tests are finite exact-rational models, not kernel verification.


## V236.16–18 and V237 (partial) — integrated development

- V236.16: affine path derivatives from actual Fréchet derivatives, mixed coordinate expansion, explicit finite-horizon Gevrey bounds, the quadratic phase and selector velocity, support-localized derivative estimates, and integration with the existing double-periodization Fourier theorem. The result `v23616_actual_chart_fourier` no longer takes a composed derivative budget as a separate hypothesis; it takes actual mixed cutoff derivative bounds, matrix/period/support bounds and smoothness.
- V236.17: slow integer numerator catalog, exact equality selector, residue catalog and cardinality, finite residue reindexing and regrouping, restored frequency evaluation and common-denominator numerator growth, dimension-zero chart case.
- V236.18: candidate bridge from the original ordered coordinate partials to the mixed Fréchet jets, at integer Gevrey order; exact regrouping of a supported lattice sum into finitely many slow/residue classes with each inner sum over the whole integer lattice.
- V237 partial: two ordinary quadratic/linear phases separate simultaneously into the remaining two slots and time; paired finite coefficient masses multiply exactly.

These are proof candidates, not a complete Lemma 4.4. The exact global quantitative projection-family pooling and full phase/amplitude identification, uniform cutoff construction/complexity, and positive-dimensional progression separation remain to be proved and integrated. The exact LSS dependency and subsequent analytical sections remain open/partial. No unconditional theorem declaration or new proof-placeholder token was introduced.

### Run and audit

```bash
python3 scripts/test_v23616_models.py
python3 scripts/verify_v226.py --bootstrap
python3 scripts/verify_v226.py --bootstrap --require-main
```

The new exact rational test suite passed 6,520 checks in a standalone run. In the cumulative run the first 16 stages passed; the process was interrupted by the execution limit during the final model stage. The final stage passed independently. Lean/Lake remain unavailable and the pinned toolchain could not be installed in this environment. The source audit passed (357 modules, 2,131 theorem/lemma tokens, no missing imports, no flagged proof placeholders); all 30 new declarations are candidates awaiting compilation and requested-axiom audit. See the report for the distinction between the interrupted cumulative run and the successful independent test.

### V236.19–V238 (uncompiled candidates)

New source candidates restore the actual matrix phases of the original chart, reassemble its residue families, control collisions, and develop positive-dimensional progression separation and finite cube reindexing. The complete paper and unconditional main theorem are **not** certified. See `FULL_PAPER_STATUS.md`.

Fast kernel diagnostics (does not run model regressions):

```bash
python3 scripts/verify_v226.py --bootstrap --build-only
```

Full existing verification command: `python3 scripts/verify_v226.py --bootstrap`. To demand the unconditional main theorem, add `--require-main`.

### V236.20–V238.2 (uncompiled integrated candidates)

This revision connects the actual residue Fourier theorem to the actual restored chart, chooses all coefficient functions before evaluation, bounds finite-family Fourier mass and truncation error, and develops continuous cube measure preservation and the positive mixed L2 and bounded integrand L1 estimates. The `v2381_positive_cube_L2` theorem is not Gowers–Cauchy–Schwarz or the full U3 seminorm theorem. Cutoff existence and uniform quasipolynomial accounting, positive-dimensional progression amplitude separation, continuous/discrete cube convergence, the exact LSS inverse theorem, later sections, and the final unconditional main theorem remain open.

Run `python3 scripts/test_v23620_models.py` for the new finite models, then `python3 scripts/verify_v226.py --bootstrap --build-only` for compiler diagnostics. `--require-main` additionally demands the unconditional main result. Lean/Lake are absent locally; no successful compilation or axiom audit is claimed.

### V238.3–V238.4 (uncompiled candidates)

Develops continuous diagonal cube energy in iterated Haar coordinates, continuous Cauchy–Schwarz, a section-reflection bound, the conditional three-step reflection iteration, and the continuous-to-discrete no-wrap and approximation-transfer infrastructure. It does not prove the full Gowers–Cauchy–Schwarz theorem, the complete U3 seminorm, the concrete grid convergence, the LSS theorem, or the main theorem.

```bash
python3 scripts/test_v23834_models.py
python3 scripts/verify_v226.py --bootstrap --build-only
```

Strict main gate: `python3 scripts/verify_v226.py --bootstrap --require-main`.

### V238.5–V238.7 (uncompiled candidates)

Direct mixed Haar last-axis reflection and actual face averages, diagonal Fubini bridge, and positive-region groundwork. The other two axes, Gowers–Cauchy–Schwarz, U3 seminorm and concrete Riemann grid convergence remain open. See `REMAINING_WORK_V23857.md` for the item-by-item worklist. New finite tests: `python3 scripts/test_v23857_models.py`. Compile first: `python3 scripts/verify_v226.py --bootstrap --build-only`.

### V238.8–V238.9 (uncompiled candidates)

Adds common product-Haar Fubini, cyclic relabeling and measure preservation, all-axis reflection and the mixed Gowers inequality for measurable unit-bounded inputs, including the real eighth-root and actual diagonal cube identity. These candidates do not establish the full U3 seminorm, continuous-to-discrete convergence, LSS, or the main theorem. See `REMAINING_WORK_V23889.md`.

```bash
python3 scripts/test_v23889_models.py
python3 scripts/verify_v226.py --build-only
```

Use `--bootstrap` when network access is available; add `--require-main` for the strict main theorem gate.

### V238.10–V238.12

New uncompiled bounded seminorm, mixed cube L2, truncation-limit and L2 seminorm proof candidates for measurable representatives. Run `python3 scripts/test_v2381011_models.py` for the finite regression suite and `python3 scripts/verify_v226.py --bootstrap --build-only` to prioritize the pinned Lean build. The full paper is not certified.


### V238.13–V238.14 (uncompiled candidates)

Adds a.e. invariance of the actual mixed Haar cube, L2 norm conversion, arbitrary `MemLp` input estimates, U3 Lipschitz and quantitative mixed continuity, concrete period-16 Haar normalization and positivity of the interval-indicator denominator. Compile first using `python3 scripts/verify_v226.py --bootstrap --build-only`. Finite regression: `python3 scripts/test_v2381314_models.py`. These candidates do not establish the full manuscript or the LSS dependency.

### V238.15–V238.16 (uncompiled candidates)

Adds exact cyclic embedding, cell-average/Haar quadrature, vertex compatibility, discrete L1 stability and an explicit tensor replacement mechanism. Full four-coordinate convergence and LSS remain open. Run `python3 scripts/test_v2381516_models.py`; prioritize `python3 scripts/verify_v226.py --bootstrap --build-only`. See `REMAINING_WORK_V2381516.md` and `V2381516_REPORT.json`.
