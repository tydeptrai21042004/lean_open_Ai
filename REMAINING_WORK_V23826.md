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
