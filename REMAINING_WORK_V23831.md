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
