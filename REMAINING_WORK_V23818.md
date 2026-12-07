# V238.18 — exact cyclic identification and continuous cell convergence candidates

Manuscript SHA-256: `24b584066ae76b2f28dc03d32a2b0a2cdc3b4f92e0e82f4a3d133f28ccc5a936`.
Basis: Lemma 4.9, manuscript pp. 23–24. These are Lean source candidates, not certified theorems.

New module `OpenAI086/PaperProofs/PaperCubeMeshLimit.lean`: exact tuple/Fin 3 reindexing, normalized finite cube perturbation, atomic product integral identification, continuous kernel and compact section modulus, continuous grid and cell-average convergence, and full-circle L1 contraction.

## Remaining mathematical and verification obligations

1. **Kernel build first.** Compile with the pinned toolchain and Mathlib. New and prior declarations have not been elaborated in the development environment. Repair actual compiler diagnostics and verify every requested axiom audit. No numerical regression result constitutes a kernel proof.
2. **General bounded measurable input.** Prove bounded continuous L1 approximation on the actual probability circle, e.g. density of continuous functions followed by continuous projection onto the closed unit disk. Combine the full-circle cell L1 contraction with the continuous cube L1 perturbation (previous V238.2 lintegral estimate) and normalized cyclic perturbation to discharge the hypotheses of `v2384_transfer_limit`. Establish interval-integrability and handle a.e. representatives. Do not assume the desired convergence.
3. **Actual interval zero extension.** Identify the full-circle cell means with the zero-extended sequence on [0,L), accounting for the measure-zero endpoints and period representatives. Apply the general measurable result to both the input and the indicator denominator, use `v23814_indicator_positive` and `v23816_ratio_eventual`. Audit the exact normalization and eighth-root conversion. Prove the no-wrap correspondence in the actual cube integral/sum, not only a pointwise inequality.
4. **Theorem 4.7.** Formalize or import a kernel-verified quantitative degree-two Leng–Sah–Sawhney theorem with concrete filtered nilmanifolds, polynomial sequences, rational Malcev basis, and the stated quantitative complexity. The current abstract external interface cannot serve as unconditional evidence.
5. **Finish Lemma 4.9.** Convert the nilsequence witness to bounded chart atoms with quantitative budgets, exact floor interpolation and correlation transfer. Audit Definition 4.1 and Lemma 4.9 against the original manuscript.
6. **Remaining analytical sections.** Complete Lemma 4.4's actual Gevrey/Fourier quantitative estimates, and Sections 5–9: adaptive approximation, curvature localization, side variation and mixed-norm bounds, persistent component square energy, hereditary tops, and sparse-count applications. Finite proxies do not prove the corresponding analytical estimates.
7. **Section 10 and Theorem 1.1.** Prove the parameter choice and normalized absorption (Proposition 2.3), uniform local estimate (Theorem 2.2), outer reduction, and the unconditional main estimate. Pass `--require-main` and audit all 59 exact statements independently.

Run `python3 scripts/test_v23818_models.py`, then `python3 scripts/verify_v226.py --bootstrap --build-only`.
