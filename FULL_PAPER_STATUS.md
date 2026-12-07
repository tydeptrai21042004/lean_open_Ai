# V238.32 — Sparse hull charging (uncompiled)

Manuscript p.62, Section 7.7: for each configuration, disjoint good sets with measure at least 7/8 of the corresponding piece measure let us charge actual measure-weighted products of the two root stack sizes to the joint squared hull maxima. The new module `OpenAI086/Section07_08_Sides/HullSparseCharging.lean` proves this as a candidate with finite configuration and piece indices. The general finite measure can be restricted Lebesgue measure on the root. All unused pieces may be empty. Disjointness is required only within each configuration. The cap is (8/7) sqrt(A) sqrt(B) times root measure. Specializing A=P G0 and B=G0 and using a supplied coupled short-block cost H/P gives (8/7) H G0 / sqrt(P) times root measure. The cost is already coupled at a fixed offset; this argument does not sum absolute values separately over the band labels.

New candidates: `v23832_disjoint_indicator`, `v23832_hull_pair`, `v23832_sparse_hull_charge`, `v23832_near_band_scale`.

The actual stopping construction of good sets, the weak maximal distribution estimates and common cuts, randomized fixed stacks and short-block bound H, and Proposition 8.9's linear-side energy still need proof. The derived coefficient scaling is not a full proof of (19) or Proposition 7.5. The external inverse theorem and unconditional main theorem remain open. Exact-statement and kernel certification remain 0/59.

Validation: source, target inventory, and gap-review audits passed; both build-only and statement-certification commands returned 2 before Lean compilation (Lean/Lake missing). The Python test uses exact rational finite models with disjoint pieces within each configuration and overlapping configurations; it is not a proof of the general measure-theoretic claim. Run `python3 scripts/test_v23832_models.py`, then `python3 scripts/verify_v226.py --bootstrap --build-only` and `python3 scripts/certify_v23824.py --require-all` in the pinned environment.

---

# V238.30 — Masked projection lemma and Section 10 assembly (uncompiled)

- Lemma 3.2 (p.8): combine the existing actual masked synthesis, normalized-cell Bochner L² projection, unique zero-extended coefficients, D^5 average bound, and scalar residual moment identity into `V23830Lemma32Goal`. Only the active count is bounded by D, not the global label count. The target uses the earlier global private-amplitude lower bound, and still needs semantic review against the birth-cell system and kernel checking.
- Lemma 9.1: register the already existing sparse mass proof candidate `v208_sparse_mass_candidate` for `V116SparseMassGoal`. This is a new gate, not a new proof or confirmation that every detail of the printed lemma is encoded.
- Section 10 (pp.90–93): `V23830RestartData` expresses finite generations with local child-length contraction. `v23830_restart_bound` derives the exact factor 4/3. `v23830_retained_restarts` propagates the raw retained estimate using the existing ceiling and power bounds. `v23830_tuple_from_restarts` combines root packing and the exponential quality parameter. `v23830_uniform_absorption_budget` chooses the starting log before the tree and finite C_N, with an explicit overhead D. `v23830_chronological_absorb` and `v23830_actual_from_restarts` bound the actual chronological integral costs (not proxy scalar sums) and pass to the limit using the existing cutoff identity. These results are conditional on the actual restart assignments, local retained estimates, initial cost and residual convergence. They do not construct the analytic data or prove Proposition 2.3 unconditionally.

## Verification
6438 exact rational checks passed (finite tree packing and triangular budget models only). Static source, inventory and gap-review audits passed. Original PDF hash matches. Build-only and certification commands return code 2 because Lean/Lake are absent. No proof was compiled or promoted to semantic certification. Eleven gates are registered, including nine with existing proposed proof declarations. The corrected Lemma 8.6 gate remains distinct from the printed statement.

## Remaining priorities
General LSS existence (Theorem 4.7), full quantitative Gevrey chart construction and Lemma 4.9, the actual analytic retained estimates and restart assignment for Sections 5–9, uniform initial-level bound and residual convergence, Proposition 2.3, and hence unconditional Theorem 1.1. Exact-statement and kernel certification remain 0/59. The strict certification script intentionally remains fail-closed; even a successful kernel check requires semantic review.

Run `python3 scripts/test_v23830_models.py`, `python3 scripts/verify_v226.py --bootstrap --build-only`, and `python3 scripts/certify_v23824.py` in the pinned environment.

---

# V238.29 — statement gates, real cardinality caps and denominator construction

All new Lean proof bodies are uncompiled. The original manuscript hash matches the supplied PDF. No result is promoted to semantic or kernel certification.

- Lemma 2.1 (p.4): quantify the admissibility constants and reuse the actual vector-valued analytic bound; register an independent gate.
- Lemma 2.4 (pp.5–6): package the two actual outer reductions. The uniform-local-to-main implication uses the fixed admissibility constants of the existing kernel reconstruction. Its hypotheses remain open, as stated in the manuscript's implications.
- Lemma 3.3 (pp.8–9): register the actual bounded rows and nested submodule projections, add the second displayed upper bound with exponent 2m and the empty-product identity. The family is indexed by naturals and only its first m terms are used.
- Lemma 8.6 (p.70): real M reduces to floor(M), and floor(log_1.1 floor(M)) is at most floor(log_1.1 M), not necessarily equal. This transfers the corrected theorem with unchanged harmonic factor. The terminal inclusion P[N,h] ⊆ C[N,h] remains explicit; the printed theorem is not certified.
- Lemma 4.9 (p.25): derive a positive denominator P from the rational height of all d² entries, P ≤ H^(d²), and construct an integer matrix K with K=P C. Then the existing parameter-reduction candidate preserves integer samples without a separate denominator assumption. This does not construct the enlarged Gevrey chart or prove the general external inverse theorem.

## Tests and limits

16,428 exact finite checks passed. Source graph, target inventory and 59-item gap review audits passed. Both build-only and certification pipelines exit 2 before elaboration because Lean/Lake are absent. Nine numbered targets have registered gates, seven of these have existing proof candidates (one is the corrected Lemma 8.6); the main and inverse theorem remain open. No semantic review is automatically granted by the script. The entire later analytic chain and normalized absorption remain unresolved. No change to the pinned toolchain.

Run `python3 scripts/test_v23829_models.py`, `python3 scripts/verify_v226.py --bootstrap --build-only`, and `python3 scripts/certify_v23824.py`. Strict `--require-all` is intentionally fail-closed. 

---

# V238.28 — corrected Lemma 8.6 and restricted inverse witness

- The corrected Lemma 8.6 (p.70) now has a manuscript-facing Lean proof candidate with arbitrary labels, the actual real floor-logarithm, true union predicate, both harmonic estimates, and strict absorption. M is a natural cardinality cap in this target. The additional terminal inclusion P[N,h] ⊆ C[N,h] is not in the displayed printed condition for i<N; the proof uses it. This is not an exact proof of the printed statement; show that the original statement follows or amend it and justify the additional inclusion at all applications. Extend to real M if required by the intended manuscript interpretation.
- Corrected the strict reindexing bridge in FullBadHeightReindex.lean: use full_paper_bad_height_sum directly on the strict inequality.
- Constructed explicit zero-dimensional coordinate model and orbit for the large-mean branch of the quantitative inverse witness. This uses a hypothesis on the mean, not a consequence of large U³. General quantitative existence (Theorem 4.7), smooth quotient/metric theory and equivalence with the cited LSS theorem remain open. No external theorem has been proved in full.
- New declarations have proof bodies but have not been elaborated or kernel-verified. The numerical tests only check finite arithmetic models, not Lean code or general mathematical claims. The original 59-item semantic certification count remains zero.
- Run the pinned build and per-item axiom gates in a Lean-enabled environment. Later sections, Lemma 4.9, general LSS and normalized absorption remain open. The strict full-paper gate intentionally fails until proof and statement evidence exists.

Run `python3 scripts/test_v23828_models.py`, `python3 scripts/verify_v226.py --bootstrap --build-only`, and `python3 scripts/certify_v23824.py`.

---

# V238.27 — Lemma 8.5 manuscript-facing proof candidate (uncompiled)


This release adds a candidate for both conclusions of Lemma 8.5 (PDF pp. 69–70). The earlier `finite_chronological_harmonic_density` applies to `Fin M` labels. Relabel the terminal finite set via `Fintype.equivFin` and a cardinality embedding. This preserves all tested sets, their cardinalities, nesting and per-label multiplicity. Labels outside the image have zero incidence. Convert the finite harmonic sum to its range form. For n ≥ 1, apply log(x) ≤ x−1 to x=n/(n+1), then induct to obtain H_M ≤ 1+log M. For a real M≥1, use the natural floor and monotonicity of log. Both the integer and real cap statement candidates are registered; the real-cap proof is the new certification gate.

No external inverse theorem has been proved. All added Lean declarations have proof bodies, but are uncompiled. The numerical tests are not proof of the logarithmic inequality or the Lean code. The 59/59 inventory review is distinct from 0/59 exact-statement certification. The build still requires the pinned Lean/Mathlib environment. Subsequent proof priorities include lifting Lemma 8.6 to arbitrary labels and its floor-log predicate, finishing Lemma 4.9, the actual quantitative inverse existence theorem, the later analytic lemmas, and normalized absorption.

Run `python3 scripts/test_v23827_models.py`, then `python3 scripts/verify_v226.py --bootstrap --build-only`, then `python3 scripts/certify_v23824.py`. The strict `--require-all` gate intentionally remains fail-closed. No semantic review is automatically promoted by passing a kernel check.

---

# V238.26 — Local quotient and lattice isolation (uncompiled)

Seven theorem candidates in `OpenAI086/PaperProofs/PaperInverseLocalQuotient.lean` address the lattice and quotient infrastructure of manuscript Theorem 4.7, pp. 22–24. Every coordinate box of radius 1/3 is open, contains its center, and is injective under the quotient map. For points in the same coset the horizontal displacement is integral and has magnitude less than 2/3 in each coordinate, so it vanishes. Then the central correction disappears and the same argument applies to central coordinates. This gives an explicit open neighborhood isolating each lattice point. Right translation is affine in Euclidean coordinates, hence continuous; the saturation of an open set is a union of preimages under right lattice translations, giving an open quotient map.

The new `.github/workflows/lean-verification.yml` runs the pinned build on push or manually, then checks the registered exact-target candidates if the build succeeds. It uploads diagnostic logs even on failure. A failed strict main gate is expected until the main theorem exists. This workflow has not been executed on GitHub in this environment. It does not establish proof certification by itself.

## Verification
- `python3 scripts/test_v23826_models.py`: 14,201 exact-rational checks pass. These do not test topological theorems.
- `python3 scripts/verify_v226.py --build-only`: three static audits pass, exit 2 (Lean/Lake missing).
- `python3 scripts/certify_v23824.py`: exit 2 (Lean/Lake missing).
- Exact-statement certification remains 0/59; no new theorem compiled. The four existing candidate gates do not cover all 59 exact manuscript statements.

## Open obligations
Kernel compilation of all candidates; actual local homeomorphisms and smooth atlas, Hausdorff quotient, Malcev metric and quantitative coordinate equivalence; quantitative existence theorem of Leng–Sah–Sawhney; completion of Lemma 4.9 and all later analytical estimates, unnumbered absorption, and unconditional Theorem 1.1. The discrete-lattice criterion is not a proof of the external inverse theorem.

## Run
Use the GitHub Actions workflow **Pinned Lean verification** or run `python3 scripts/verify_v226.py --bootstrap --build-only` locally, followed by `python3 scripts/certify_v23824.py`. Retrieve the `.verification` diagnostic artifact and address the first real compiler error. The strict `--require-all` gate remains fail-closed and cannot currently certify the entire paper.
# V238.31 — Group aggregation and spatial power assembly (uncompiled)

The original 93-page PDF is unchanged. This release addresses Section 7.4 (p.59) and the last integration step of Proposition 9.3 (pp.89–90), with a direct application to the retained-cell estimate of Section 10.2. It adds `OpenAI086/Section07_08_Sides/GroupPathPower.lean` to the root import. All new results are proof candidates; no Lean elaboration or kernel proof check has been run.

## New mathematical components

- `v23831_group_size_sq`, `v23831_group_size_point`, `v23831_group_pair`: group aggregation as the square root of the actual finite sum of squares, with Cauchy–Schwarz and no group cardinality factor.
- `v23831_group_three`, `v23831_group_three_indexed`: bound the norm of the complex group sum by the product of three aggregated sizes, handling a shared or group-dependent third factor. The bounded fourth factor/local form constant is `D`.
- `v23831_frozen_flag`: in a normed additive group, if the current size is at most C>0, the indicator of frozen size greater than 2C is at most the squared norm of the difference divided by C². This handles the local flag, not propagation through ancestor hulls.
- `v23831_integrate_path_cap`, `v23831_path_filter`: derive indicator integrability automatically from finite measure and measurable cells; convert the indicator sum to the cells containing a given point.
- `v23831_three_side_spatial`, `v23831_group_spatial_power`: integrate the three square path caps and group estimate against actual spatial measure. The bound is 3 D^p (ABC)^p times root measure for p≥2/3, with A,B,C positive square-root budget caps. The power is applied after summing groups. The factor 3 is harmless relative to the manuscript polynomial budget; this is not a sharp Hölder constant claim.
- `v23831_core_spatial_min`: from a powered path cap K and weighted absolute-error budget E times root measure, derive (η^(1−p)K+E) times root measure, with the original complex cell total inside its minimum. Numerical errors are not powered. The supplied measure can be Lebesgue measure restricted to the finite root; for cells contained in the root it gives their ordinary length.

The new candidates do not construct the side factors, pathwise caps, kernel estimates, the near-band bound, or the core counts themselves. Proposition 7.5 and Proposition 9.3 remain open as full manuscript theorems. Their gap review links now point to the new conditional components. The external LSS theorem and Proposition 2.3 are unchanged.

## Verification
- `python3 scripts/test_v23831_models.py`: 5,600 exact rational model checks passed (including dyadic lengths, p=3/4 with rational fourth powers, empty group families and signed real group sums). These do not verify Lean proofs or arbitrary complex integrals.
- `python3 scripts/verify_v226.py --build-only`: exit 2, all three static audits pass, Lean/Lake unavailable.
- `python3 scripts/certify_v23824.py --pdf <original.pdf>`: exit 2, original hash matches, Lean/Lake unavailable.
- 59/59 mapped and gap-reviewed, 11 numbered gates registered (9 with existing candidates), 0/59 exact-statement/kernel certified. No increase in certified results.

## Next proof priorities
Derive the actual strong side budgets and local form bound from the fixed stacks and common cuts; prove the unpowered near-band estimate (19); derive the powered path caps from core tuple tests, interpolation, group/amplitude/frequency counting; finish the external inverse theorem and Gevrey chart construction; resolve the remaining analytic inputs of Sections 5–9 and the unconditional absorption. Compile against the pinned toolchain, audit axioms and compare complete statements to the PDF before any certification. The `--require-all` gate remains fail-closed.

## V238.33 — Hull first-crossing candidates

See `REMAINING_WORK_V23833.md` for the constructed first-crossing family, retained caps on entire cells, measured weak L1 and common-cut event domination. 13 new uncompiled declarations. The logarithmic truncated-maximal integral estimate and the actual energy/short-block inputs remain open. No change in exact-statement or kernel certification.

## V238.34 — Logarithmic maximal caps and common-cut loss

See `REMAINING_WORK_V23834.md`. Thirteen additional uncompiled candidates give the dyadic truncated-maximal integral bound and common-cut measure charge from actual hull support and stack-energy hypotheses. The fixed-stack data and short-block comparison remain open. Exact-statement/kernel certification remains 0/59.

### V238.35
Fourteen uncompiled candidates in `FixedSideStacks.lean` give the arbitrary additive binary expansion, actual orthogonal-product single-grid jump/base bounds, coupled average bound and rolling split. Actual spatial restrictions and common inputs, aggregate stack energies, randomization and short-block comparison remain open. Exact-statement/kernel certification remains 0/59. See `REMAINING_WORK_V23835.md`.

### V238.36
15 new uncompiled candidates in `IndependentSideSigns.lean`: explicit sign-flip covariance, independent matched-position/band selection, Hilbert second and single-family fourth moments, conditional aggregate band energy. The actual spatial common-input construction and aggregate energy (18), higher moments, short-block comparison and external inverse theorem remain open. See `REMAINING_WORK_V23836.md`. Exact-statement and kernel certified counts remain 0/59.

### V238.37
15 uncompiled declarations in `HigherSideMoments.lean` provide sixth/eighth and double-sign eighth moment candidates from actual finite uniform sign cubes, not assumed moment bounds. The spatial common-input construction, actual Equation (18) energy, short-block comparison and external inverse theorem remain open. Exact-statement/kernel certification remains 0/59. See `REMAINING_WORK_V23837.md`.

### V238.38
13 uncompiled proof candidates in `SpatialCommonInputs.lean`: measurable common supports, restriction contraction, inherited locality, fixed-grid and inner-block aggregate charges. Actual Lemma 7.3 endpoint budgets and the full rolling construction remain open. Exact-statement and kernel certification remain 0/59.
