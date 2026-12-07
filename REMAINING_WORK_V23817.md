# V238.17 — remaining work

Source: supplied 93-page manuscript, October 5, 2026, pp. 22–26.
SHA-256: `24b584066ae76b2f28dc03d32a2b0a2cdc3b4f92e0e82f4a3d133f28ccc5a936`.

## New source candidates (not kernel checked)

- `v23817GridMeasure`: finite weighted Dirac measure on the actual period-16 mesh.
- Probability mass and Bochner finite-average identity; comparison with the previous one-coordinate Haar quadrature.
- Outer-coordinate replacement by Fubini, two-coordinate quadrature with separate errors, and four-coordinate quadrature with total error at most four times the uniform section error.
- Concrete circle section measurability and product quadrature, and convergence given interval-integrable sections and a vanishing uniform mesh modulus.

## Unclosed obligations, in order

1. Build the existing project with the pinned Lean/Mathlib. Resolve all actual compiler errors, including API/elaboration issues in the new candidates. Run requested axiom checks. No Lean/Lake is installed in the development environment; network bootstrap is unavailable (GitHub DNS failure).
2. Derive interval integrability and a vanishing section modulus for continuous cube kernels from compactness/uniform continuity, rather than assuming those premises.
3. Identify the empirical product integral with the normalized cyclic four-fold sum `v27RawCube`, including the Fin 3 indexing, and connect cell means to point samples. A continuous kernel quadrature by itself is not the cell-average convergence assertion.
4. Prove bounded continuous L1 density for measurable unit-bounded circle functions (with a boundedness-preserving approximation), establish the exact normalized L1 contraction for all 16L cell means, and use both cube perturbation bounds to transfer the limit to arbitrary bounded input. Identify the actual zero-extended interval cell sequence, including the interval indicator, and derive convergence of both numerator and denominator of `v27IntervalCubeRatio`. The previous positive denominator and eventual ratio candidates remain available.
5. Discharge the quantitative degree-two Leng–Sah–Sawhney inverse theorem (Theorem 4.7), concrete nilmanifold and polynomial orbit, quantitative Malcev coordinate chart expansion and exact floor interpolation, correlation transfer and the resulting continuous witness (Lemma 4.9).
6. Continue the manuscript targets in Sections 5–10, then certify each exact statement, normalized absorption, and unconditional Theorem 1.1.

See `REMAINING_WORK_V2381516.md` for the complete prior checklist. All source and numerical tests remain separate from Lean kernel certification.
