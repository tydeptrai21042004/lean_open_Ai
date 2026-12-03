# V238.15–16 remaining work

## V238.15–16 update (uncompiled candidates)

- Lemma 4.9, pp. 23–24: exact cyclic homomorphism from ZMod (16L) to AddCircle 16, real cell means and their local oscillation bounds, exact interval partition and normalized Haar cell-mean identity, one-dimensional Haar quadrature, grid/cube vertex compatibility, finite vertex permutations and marginal counts, discrete raw cube perturbation, and L1 contraction of real cell averages now have explicit source candidates.
- The generic probability-product replacement lemma and four-error inequality are available for tensorizing one-coordinate quadrature. The actual atomic grid measure, four-coordinate tensor quadrature and continuous-limit argument, bounded continuous L1 density and transfer to the paper's discrete interval definition remain to be established. The positive-ratio transfer is still conditional on convergence.
- Theorem 4.7 (quantitative LSS), Malcev nilsequence-to-chart conversion and quantitative correlation transfer remain open. None of the new scripts has been kernel-checked.
- Full-paper inventory remains 59 mapped, 21 classified, 38 unreviewed, 0 exact-statement/kernel-certified. Build-only gate exits 2: Lean/Lake missing.

### Next exact obligations

1. Compile existing candidates and repair actual elaboration failures.
2. Construct the uniform atomic grid measure and its product, connect the one-dimensional quadrature to all four coordinates, and prove convergence for continuous functions.
3. Prove the bounded continuous L1 approximation and exact identification with `v27RawCube` / `v27IntervalCubeRatio` and interval cell averages.
4. Discharge quantitative LSS (Theorem 4.7), the Malcev chart approximation, and the final continuous witness extraction in Lemma 4.9.
5. Continue all later-section analytical dependencies and certify all manuscript statements separately.

# V238.13–14 current obligations

Current priority: compile the pinned toolchain and repair Mathlib API/elaboration errors. No exact-statement or kernel certification is asserted.

New source candidates cover the Haar cube's almost-everywhere invariance, genuine `eLpNorm` bounds, quantitative mixed continuity and the explicit period-16 support extension/positive denominator. The actual continuous-to-discrete Riemann-sum theorem, quantitative LSS, nilsequence-to-chart construction and the rest of the previous worklist remain open.

Historical full-paper checklist follows; entries for 4.8 and 4.9 should be read with this update.

# Full-paper remaining work — V238.10–V238.12

Manuscript: An L3 Bound for the Trilinear Hilbert Transform, 93 pages, dated October 5, 2026.
PDF SHA-256: `24b584066ae76b2f28dc03d32a2b0a2cdc3b4f92e0e82f4a3d133f28ccc5a936` (identical to prior upload).

This checklist is a development plan, not a statement-equivalence or kernel certificate. Each item requires an exact target and a proof that uses only the manuscript hypotheses plus verified dependencies. Even a compiled conditional candidate is not necessarily the full result.

| Item | Manuscript heading | Current inventory status | Remaining obligation |
|---|---|---|---|
| Theorem 1.1 | Main bound / uncaptioned result | analytic target candidate | Prove unconditional operator bound, principal value existence and unique bounded extension; audit exact target. |
| Lemma 2.1 | Local absolute estimate | proof candidate linked to target | Audit full exponent polytope, vector-valued local norms and kernel support; compile interpolation proof. |
| Theorem 2.2 | Uniform local estimate | equivalent analytic targets candidate | Prove uniform bound on actual C_N for some fixed q in (2,3), independent of depth. |
| Proposition 2.3 | Normalized absorption estimate | conditional absorption and terminal regrouping candidates | Construct normalized absorption from Sections 5–10, rather than assuming expansion/side/core hypotheses. |
| Lemma 2.4 | Outer reduction | reduction candidate | Close actual stopping reduction, Gevrey kernel decomposition, maximal bound and PV dominated convergence. |
| Lemma 3.1 | Packing of attempts | proof candidate linked to target | Compile recursive packing and exact restart normalization. |
| Lemma 3.2 | Coefficient and projection bounds | active mask analytic proof candidates | Verify augmented columns, Gram inverse, private coordinates and moment identity for actual normalized L2. |
| Lemma 3.3 | Products of nested prefixes | joint analytic proof candidate | Compile ordered products of nested orthogonal projections with arbitrary rows and square variation. |
| Lemma 3.4 | Compression | birth local atomic and polar compression candidates | Connect stopping partitions, representative energy, coefficient error, complements and fixed averages with depth-independent polylog bound. |
| Lemma 3.5 | Height bins | paper height scalar sup vector candidates | Close rational dependence/minor estimate, occupied bins, scale count and vector-norm tails. |
| Definition 4.1 | Quadratic chart atom | concrete definition candidate | Match chart dimension, height, support and all derivative orders to the exact manuscript definition. |
| Lemma 4.2 | Elementary chart operations | source mapping unreviewed | Formalize chart conjugation, products, affine shifts and quantitative Gevrey complexity. |
| Lemma 4.3 | Scale-wise Weyl alternative | partial analytic weyl candidates | Complete Fourier-return estimates, isotropic subspace, rational projection and lattice transference, including uniform budgets. |
| Lemma 4.4 | Chart expansion and uniform tails | integrated matrix phase residue fourier candidates | Construct Gevrey selectors and periodic cutoffs; connect normalized charts, frequency height and global pooled tails with exact quasipolynomial complexity. |
| Lemma 4.5 | Progression separation | partial actual chart phase separation candidates | Construct partition of unity and coupled amplitude Fourier factorization for positive-dimensional atoms; control normalized factors and shell decay. |
| Lemma 4.6 | Single-scale separation | partial linear modulation and error candidates | Prove actual convolution multiplier bound by Plancherel, separated uniform kernel approximation and frequency-height dependencies. |
| Theorem 4.7 | Leng–Sah–Sawhney | abstract external interface only | Formalize or import and verify exact degree-two LSS theorem with Malcev coordinates and quantitative bounds; no extra axiom in unconditional gate. |
| Lemma 4.8 | Elementary cube bounds | integrated L2 seminorm and continuity candidates | Compile the actual mixed cube, a.e. congruence, norm conversion, seminorm, and period-16 normalization; check exact statement and optionally bundle as a seminorm on Lp. |
| Lemma 4.9 | Continuous bounded inverse | partial inverse-transfer and positive denominator candidates | Prove actual cyclic-grid Riemann convergence, L1 density transfer, quantitative LSS input and nilsequence-to-chart construction, and correlation transfer. |
| Lemma 4.10 | Structured, uniform, and L1 decomposition | finite proxy catalog | Actual Hahn–Banach decomposition with structured bounded part, uniform residual, L1 error and quantitative budgets. |
| Lemma 4.11 | A generalized von Neumann bound with one L2 input | finite proxy catalog | Actual mixed four-linear generalized von Neumann bound with one L2 input. |
| Lemma 4.12 | Local detection | finite proxy catalog | Apply structured decomposition and separation to obtain local detection and quantitative witness. |
| Lemma 5.1 | A scale sum for one separated term | finite proxy catalog | Prove absolute scale sum for one separated term, retaining cancellation and depth-uniform budgets. |
| Corollary 5.2 | A finite predictor list | finite proxy catalog | Build actual finite predictor catalog with uniform tails. |
| Lemma 5.3 | Delayed predictor replacement | source mapping unreviewed | Verify delayed predictor replacement for general augmented input, including private-coordinate correction. |
| Lemma 5.4 | Inherited adaptive approximation | finite proxy catalog | Construct inherited adaptive fits and uniform residual detection with bounded path births. |
| Lemma 5.5 | The two-earliest-increments expansion | finite proxy catalog | Prove exact two-earliest-increments expansion on refining partitions. |
| Proposition 5.6 | Truncating the two high positions | finite proxy catalog | Bound truncations of both high positions and all replacement errors with chosen accuracies. |
| Lemma 5.7 | Few active scales for a fixed triple | finite proxy catalog | Bound active scales for actual fixed triple uniformly in unrestricted frequencies. |
| Proposition 5.8 | Reduction to the active cell minimum | finite proxy catalog | Construct active-cell pair-small minimum and connect normalized base patterns. |
| Lemma 6.1 | Separation of different tags | finite proxy catalog | Establish different-tag separation and rational frequency budget. |
| Lemma 6.2 | Endpoint bounds along a short path | finite proxy catalog | Prove quantitative endpoint bounds along short paths. |
| Lemma 6.3 | Color budget and exceptional roots | finite proxy catalog | Construct color changes, exceptional roots and controlled total length. |
| Lemma 6.4 | Mask inclusion, closure, and separation | finite proxy catalog | Prove historical mask inheritance, closure and separation. |
| Lemma 6.5 | Bessel separation of usable endpoint spaces | finite proxy catalog | Actual Bessel separation across usable endpoint spaces and full containing cells. |
| Lemma 6.6 | A uniform same-tag test | finite proxy catalog | Construct same-tag test family and uniform quantitative approximation. |
| Lemma 6.7 | Catalog closure and its budget | finite proxy catalog | Build finite main/helper catalog closure and prove budget. |
| Proposition 6.8 | Localization into current groups | finite proxy catalog | Exact current-group localization identity with bounds, all branches and mask ordering. |
| Lemma 6.9 | Outgoing filters and near-band defects | finite proxy catalog | Transfer outgoing filters and prove near-band defect identities, retaining coupling. |
| Lemma 7.1 | Main bound / uncaptioned result | finite proxy catalog | Prove actual weighted mixed-norm maximal estimate for relevant measure spaces. |
| Lemma 7.2 | Short-block comparison | finite proxy catalog | Prove short-block comparison with exponent O(q−2) and C_N dependence. |
| Lemma 7.3 | Variation on certified endpoint cells | finite proxy catalog | Certified endpoint variation bound for actual coarse outputs. |
| Lemma 7.4 | Side stacks | finite proxy catalog | Construct fixed side stacks, offsets, and hull/square bounds. |
| Proposition 7.5 | Side estimate | finite proxy catalog | Combine side terms with correct grouped near-band sums, energy hypothesis and common cuts; close via Prop 8.9. |
| Lemma 8.1 | First-match expansion and bounded lift | finite proxy catalog | Construct first-match expansion and bounded lift, retaining fixed modes thereafter. |
| Lemma 8.2 | Exceptional blocks and the tiny rational space | finite proxy catalog | Prove exceptional block count and tiny rational-space bound from actual frequency data. |
| Lemma 8.3 | Height stabilization | finite proxy catalog | Prove height stabilization and multiplicity using actual rational-height estimates. |
| Lemma 8.4 | Coherence of good predicates | finite proxy catalog | Prove coherence of good predicates on CURRENT components. |
| Lemma 8.5 | Entry-rank summation | finite manuscript target candidate | Compile exact entry-rank summation and match manuscript cardinalities. |
| Lemma 8.6 | Bad-density chains | corrected finite target candidate | Compile corrected bad-density chain statement and verify final inclusion in every use. |
| Lemma 8.7 | Separated mode rows | finite proxy catalog | Prove actual separated mode rows via oscillatory bounds and Bessel estimates. |
| Lemma 8.8 | Composition with the lift and main histories | finite proxy catalog | Insert lift, main histories and ordered projections with compression and joint endpoint Bessel bound. |
| Proposition 8.9 | Square energy of the linear side | finite proxy catalog | Prove square energy for exact coefficient subtotals and all offsets, discharging Eq (17). |
| Lemma 8.10 | Hereditary representatives | source mapping unreviewed | Construct hereditary representatives and nonadjacency of different overlapping tops. |
| Lemma 8.11 | Component-size comparison | finite proxy catalog | Prove actual component-size comparison, almost orthogonality and floor errors. |
| Proposition 8.12 | Top count | finite proxy catalog | Construct first tops, common cuts and joint pathwise label/amplitude count (28). |
| Lemma 9.1 | Sparse mass of separated progression tests | proof candidate linked to target | Audit full sparse-count lemma with every triple witness, separation, pure-shift gap and three-core side budget. |
| Proposition 9.2 | Counts for the tested core tuples | finite proxy catalog | Verify every sparse-count hypothesis for actual progression tests; prove scale-power sum. |
| Proposition 9.3 | Powered estimate for the core terms | finite proxy catalog | Combine groups/amplitudes and successful-height selection with all quantitative parameters; gain eta^epsilon. |

## Unnumbered integration requirements

- Section 10.1: Construct every restart from actual exceptional sets, prove packing and inherited normalization.
- Section 10.2: Sum retained cells with the actual Section 7–9 estimates, preserving coupled bands and cell minima.
- Section 10.3: Prove parameter order is noncircular, with exponents independent of q where required; choose q near 2 only after the necessary fixed exponents.
- Section 10.4: Sum all base expansions and discharge the actual normalized absorption goal; eliminate intermediate mathematical assumptions.
- Full verification: compile pinned Lean and Mathlib, verify all exact targets, inspect axiom dependencies and prove the main theorem without additional assumptions.

## Priority gates

1. V226: get a real compiler log and fix earliest diagnostic. Do not equate static tests with Lean checking.
2. Finish exact Sections 2–4 (including LSS).
3. Complete Sections 5–6 using concrete projections and charts.
4. Complete Sections 7–8 jointly (side estimate depends on square energy).
5. Complete Section 9 sparse test application and Section 10 parameter absorption.
6. Verify the unconditional main theorem and the bounded extension; certify all 59 items separately.

The present archive has 21 individually classified items, 38 unreviewed items and 0 exact-statement/kernel-certified items by the repository audit.
