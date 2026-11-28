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
