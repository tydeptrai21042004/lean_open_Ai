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

The original main theorem and bounded extension targets remain in `PaperStatement.lean` and `PaperV41MainGoal.lean`. There is no unconditional native proof of the main theorem yet. The exact LSS inverse theorem, full interpolation, compression, adaptive localization, weighted maximal estimates, side/core counting, and final absorption remain incomplete. The printed Lemma 3.5(2) needs the dimension factor correction; the terminal inclusion in Lemma 8.6 must be justified. The LSS interface remains an external assumption.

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
