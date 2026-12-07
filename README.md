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

### V238.34 verification update

See `REMAINING_WORK_V23834.md`. Run `python3 scripts/test_v23834_hull_models.py` for the new finite regression diagnostics, then the pinned build and independent certification gate. No kernel verification or full-paper completion is claimed.

### V238.35 fixed-side stack update

See `REMAINING_WORK_V23835.md` and run `python3 scripts/test_v23835_stacks_models.py`. The binary-prefix and single-grid energy candidates advance Lemma 7.4 but do not establish Eq. (18) for the actual side construction. Kernel verification remains blocked here.

### V238.36 independent sign-space update

See `REMAINING_WORK_V23836.md` and run `python3 scripts/test_v23836_sign_models.py`. The finite uniform sign-space candidates derive paired selection and Hilbert moments without assumed covariance. The full higher-moment and analytical stack estimates remain open. No kernel verification is claimed.

### V238.37 higher sign moments

See `REMAINING_WORK_V23837.md` and run `python3 scripts/test_v23837_moments_models.py`. The new uncompiled candidates derive sixth/eighth and double-sign eighth moment estimates by coordinate-flip symmetrization and weighted Jensen. Spatial inputs and actual analytical budgets remain open.

### V238.38: spatial common inputs
See `REMAINING_WORK_V23838.md` and run `python3 scripts/test_v23838_spatial_models.py`. New uncompiled candidates construct actual common L² inputs, prove stage locality, and conditionally charge fixed-grid jump energies to earlier endpoint regions.
