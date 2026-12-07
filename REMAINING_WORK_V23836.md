# V238.36 — Independent side signs (uncompiled)

Source: Lemma 7.4, manuscript pp. 60–61; Lemma 7.2, p.56 requires additional eighth and higher moments. Original manuscript SHA-256 unchanged. New module `OpenAI086/Section07_08_Sides/IndependentSideSigns.lean` is imported at the root.

## Mathematical additions
- Explicit finite uniform probability spaces `(I → Bool)` and normalized averages over them. Coordinate flip is an involution, preserving the full uniform sum. `v23836_covariance` derives the Kronecker covariance rather than assuming it.
- `v23836_matched_selector` derives the coupled band and position selection from three nested uniform averages, with arbitrary coefficients in a characteristic-zero field (including complex coefficients and fixed cell signs). It retains the prescribed band pairs in the sum; it does not establish the integral comparison.
- `v23836_second_moment` and `v23836_double_second_moment` give exact single- and double-family Hilbert second moments. `v23836_four_covariance` handles the all-equal case exactly, `v23836_four_majorant` bounds it by the three pairings, and `v23836_fourth_moment` gives the single-family fourth-moment bound 3*(sum squared norms)^2. Complex Hilbert spaces can be realified; explicit analytic integration into Lemma 7.2 is not yet constructed.
- `v23836_aggregate_bands` sums fixed-position local energy estimates over all groups and bands, paying only the number of band indices. The local and aggregate input budgets are still hypotheses, not constructed from (17).
- 15 candidate theorem declarations with corresponding axiom-audit requests. None elaborated or checked by Lean in this environment.

## Remaining obligations
Construct actual spatial endpoint restrictions and prove endpoint locality and certified enlargement; double-prefix rolling common inputs; aggregate actual fixed banded/unbanded stacks from Eq. (17) and Lemma 7.3; iterated fourth and eighth/higher sign moments with the deterministic stack sizes; interchange finite expectation with the actual integral forms; short-block comparison Lemma 7.2; full Lemma 7.4 and Eq. (18); use the existing maximal stopping and sparse charging candidates to finish Eq. (19) and Proposition 7.5. The external LSS inverse theorem, quantitative Gevrey chart realization, remaining Section 5–9 constructions and unconditional absorption/main theorem are still open.

## Verification
`python3 scripts/test_v23836_sign_models.py`: 2,428 exact-rational assertions pass (uniform sign flip and covariance; fourth pairing rule; Hilbert second and fourth moments; matched-band selection; double second moment; finite aggregate band budgets). No claim about Lean elaboration follows from the tests.

`python3 scripts/verify_v226.py --build-only`: all three static audits pass, exit code 2 because Lean/Lake unavailable. `python3 scripts/certify_v23824.py --pdf <original.pdf>`: matching PDF hash, exit code 2 for the same reason. Source audit counts 381 modules and 2,509 theorem/lemma tokens (not verified proofs). All 59 items are mapped and reviewed; 11 candidate gates are registered, 9 with proposed proofs, and 0/59 items are exact-statement or kernel certified. No full-paper certification.
