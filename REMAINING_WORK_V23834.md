# V238.34 — Logarithmic hull maxima (uncompiled)

Source: manuscript p.61, Section 7.6. New module `OpenAI086/Section07_08_Sides/HullLogarithmicCaps.lean` integrates the full original finite-hull maxima (not maxima recomputed only at surviving uses) and derives quantitative bounds for the common first-crossing family in V238.33.

## Mathematical candidates

Let the total support measure of the original hulls be at most M R and their total nonnegative stack energy at most e R, where M >= 1 and e > 0. Write b=e/M. The individual threshold is T=C e with C >= 1. For each dyadic threshold t, pointwise `min(2t,m) <= min(t,m) + t 1_{m>t}`. Integrating and summing uses the actual weak L1 estimate to charge each successive layer by e R. The base layer costs at most b M R=e R. With n=ceil(log_2(C M)), the truncated integral is at most (n+1)e R, hence at most `(2 + log(2+C M)/log 2) e R`. This is a slightly larger absolute constant than the continuous layer-cake bound and has the required logarithmic dependence.

- `v23834_max_measurable`, `v23834_hull_measurable`, `v23834_hull_support`: finite hull maxima and support.
- `v23834_double_point`, `v23834_base_point`, `v23834_level_integral`, `v23834_dyadic_trunc`, `v23834_log_horizon`: dyadic layer bound and logarithmic choice of horizon.
- `v23834_hull_distribution`, `v23834_hull_log_trunc`: obtain the distribution and truncated-integral bound from actual cell-average hypotheses, total stack energy and support.
- `v23834_joint_markov`, `v23834_common_cut_bound`, `v23834_common_log_loss`: integrate the actual truncated maxima and bound the sum of lengths of the constructed common first roots by `R/C + (2+log(2+C M)/log 2) e R/U` for joint threshold U>0.

For a desired relative cut loss rho>0, choose C>=2/rho (and >=1) and U>= (2/rho)(2+log(2+C M)/log 2)e. Then the displayed bound is at most rho R. The arithmetic threshold choice is a consequence of the candidate inequality, not an additional kernel-checked theorem. The zero-energy case is not packaged by the positive-budget theorem (one can use any positive overestimate). Actual fixed-stack construction and its energy/support estimates, simultaneous cuts for several families, short-block comparison, the full near-band argument and Proposition 7.5 are not established unconditionally. General inverse theorem, Gevrey chart construction, the remaining analytical estimates, Proposition 2.3 and Theorem 1.1 remain open.

## Verification

- `python3 scripts/test_v23834_hull_models.py`: 303 finite-tree model cases, 9586 exact rational assertions passed, including empty groups, loose budgets, dyadic layers, Markov and the small relative stopping cost. The name is distinct from the pre-existing `test_v23834_models.py` for V238.3–4 cube tests, which is preserved.
- `python3 scripts/verify_v226.py --build-only`: exit 2, static source, target inventory and gap review audits passed; Lean/Lake unavailable.
- `python3 scripts/certify_v23824.py --pdf <original.pdf>`: exit 2, manuscript SHA-256 matched, missing toolchain. No kernel execution.
- 379 modules, 2480 theorem/lemma tokens (not verified proof count); 59 mapped and gap-reviewed, 0 exact-statement/kernel certified. No new manuscript-level certification is claimed.

## Next

Derive the actual fixed randomized side stacks (Lemma 7.4), their energy budgets (18), the linear-side square budget (17), and the short-block comparison. Integrate with the sparse charging candidates to prove (19) and the conditional side estimate, then resolve the other main analytical dependencies. Compile the existing candidates against the pinned toolchain and correct the first actual diagnostics before any certification.
