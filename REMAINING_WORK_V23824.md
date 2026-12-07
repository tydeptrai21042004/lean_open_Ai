# V238.24: statement gates and concrete inverse coordinates

Manuscript SHA-256: `24b584066ae76b2f28dc03d32a2b0a2cdc3b4f92e0e82f4a3d133f28ccc5a936`.

## Exact-statement review

- Lemma 3.1 (p.7): `V228Lemma31Goal` encodes the finite generation family with a parent map. Disjointness and interval geometry are not needed by the numerical inequality; the local child-length bound is present. Both total length and total cost conclusions are included. `v228_lemma31_candidate` is a proof candidate for this encoding. An independent correspondence review for the spatial attempt construction and a successful build are still required for certification.
- Lemma 4.8 (pp.22–23): `V23824Lemma48Goal` now bundles zero, homogeneity, triangle inequality, the actual raw cube power, the L2 mixed bound, quantitative continuity, and the normalized interval bound. The `MemLp` conditions express the L2 domain and the interval estimate uses a.e. measurable representatives. The quantitative continuity estimate is stronger than continuity on bounded subsets. Affine normalization of arbitrary intervals and independent source-to-manuscript review remain to be checked; the proof is not compiled.
- Theorem 4.7 (p.22): the old `V51LSSWitness` uses arbitrary propositions for its nilmanifold and orbit fields, so a type check of the old interface is insufficient. `V23824CoordinateInverseGoal` is a separate, concrete-coordinate obligation with a real two-step group, integral coordinate subgroup, set quotient, polynomial orbit, sup and coordinate Lipschitz bounds, uniform dimension and coefficient bounds, and the required discrete correlation. The statement is not claimed equivalent to the cited theorem yet. `V23824CoordinateInverseGoal` has no proof.
- Theorem 1.1 (p.2): the existing no-premise main gate remains unresolved.

## Concrete coordinate construction

`PaperInverseConcreteCoordinates.lean` builds the integral coordinate subgroup, right coset quotient and explicit orbit. New proof candidates for right-translation invariance, central periodicity, unit-box representatives and arbitrary mixed differences use actual group data. Unit-box coverage is not compactness without a topology. The group difference is related to the coordinate difference. The integer closure of the bilinear map is explicit input to the model, rather than an unrestricted certificate proposition.

## What remains for Theorem 4.7

1. Topology, smooth structure, Lie group laws, discrete cocompact subgroup and the Malcev metric on the quotient.
2. Correspondence between the actual filtered nilmanifolds in the cited theorem and coordinate models; rational/height bounds and metric comparison, including reverse conversion of arbitrary adapted degree-two sequences to polynomial coordinates.
3. Prove the quantitative inverse theorem, including production of a correlated witness for every unit-bounded interval input satisfying the U3 threshold. The published reference (arXiv:2402.17994, Theorem 1.2, degree two) is not a kernel proof.
4. Quantitative Fejér approximation, Gevrey chart construction and final transfer to Lemma 4.9.
5. Exact analytical arguments in Sections 5–10 and the main theorem. No numbered item is certified just from finite regressions or source existence.

## Verification

Run `python3 scripts/test_v23824_models.py` for exact arithmetic diagnostics.
Run `python3 scripts/certify_v23824.py --inventory-only` for the per-item registry.
Run `python3 scripts/certify_v23824.py` for a pinned build followed by independent type and axiom checks. `--require-all` is deliberately fail-closed until exact-statement evidence and all proofs are registered. It is not a complete certification engine yet. Inspect `.verification/v23824/certification.json` and the logs. Current certification counts are zero because Lean/Lake are absent and compilation cannot start.
