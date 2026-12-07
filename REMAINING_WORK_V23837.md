# V238.37 — Higher sign moments (uncompiled)

Manuscript pp. 55–56 (Lemma 7.2) and pp. 60–61 (Lemma 7.4). The heavy-slot clipping estimate explicitly requires the eighth sign moment. The new module `OpenAI086/Section07_08_Sides/HigherSideMoments.lean` constructs a moment recurrence on subsets of the actual uniform sign cube from V238.36.

- Coordinate-flip symmetrization derives the symmetric mixture of adding and subtracting a vector without a new covariance assumption.
- In a real Hilbert space, writing a=||u||², b=||v||² and c=<u,v>, Cauchy–Schwarz bounds c² by ab. The sixth and eighth symmetrized powers are then bounded by the scalar even binomial expressions. Induction on the finite active set gives sixth moment <= 15*(sum squared norms)^3 and eighth moment <= 105*(sum squared norms)^4.
- Fourth-power weighted Jensen and deterministic energy normalization (including zero-energy rows) give a dimension-independent fourth-moment bound for the sum of nonnegative random squared norms. Applying the eighth-moment bound twice yields a double-sign eighth moment <= 11025*(sum squared norms)^4. This does not require independent signs for every pair of indices; the separate position and band signs are retained.
- Fifteen proposed theorem bodies and corresponding axiom audit requests. None is elaborated by Lean here. The actual analytic use of realification for complex Hilbert spaces and interchange of expectations with integration are still open; general moments above eight have not been proved here.

## Verification
`python3 scripts/test_v23837_moments_models.py`: 1302 exact-rational assertions passed, including empty/zero cases, single and double sign moments, and weighted Jensen. These are finite-model diagnostics, not kernel proofs.
`python3 scripts/verify_v226.py --build-only`: all three static audits passed; exit 2 (Lean/Lake missing).
`python3 scripts/certify_v23824.py --pdf <original.pdf>`: exit 2 (Lean/Lake missing). No exact-statement certification.
382 source modules, 2524 theorem/lemma tokens. Inventory reviewed 59/59; certified 0/59. External inverse theorem not proved.

## Remaining mathematical obligations
Actual spatial endpoint restrictions and common-input construction for the double prefix, aggregate (18) budgets from (17), explicit complex-space realization and random moment integration, short-block comparison Lemma 7.2, and completion of Lemma 7.4 and Proposition 7.5. The external inverse theorem, quantitative chart realization, analytical estimates of Sections 5–9 and unconditional Proposition 2.3/Theorem 1.1 remain open. Do not interpret the source-token count as a proof-completion percentage. Compile using the pinned toolchain and address actual compiler diagnostics.
