# V238.33 — Actual hull first crossings (uncompiled)

Source: original manuscript p.61, §7.6. V238.32 sparse charging is retained. New module `OpenAI086/Section07_08_Sides/HullFirstCrossing.lean` constructs first crossing roots from fixed individual and joint partial maxima on finite laminar cells, including branches without a use. The triggering cell and all descendants are excluded. It does not truncate the original stack scores.

## Mathematical candidates

- `v23833_first_exists`, `v23833_first_disjoint`, `v23833_removed_iff`, `v23833_mem_cuts`: selection, disjointness, coverage and membership in the constructed finite stop family.
- `v23833_partial_mono`, `v23833_deepest`, `v23833_retained_caps`: finite ancestor suprema, deepest retained cell on a path, and both retained caps at every spatial point. Empty hulls and empty retained paths use zero maxima.
- `v23833_cut_energy`, `v23833_full_max_weak`: bound the sum of lengths of first roots by actual nonnegative stack energy divided by a positive finite threshold; use coverage of the maximal superlevel set to derive the weak L1 inequality from actual cell average data.
- `v23833_dyadic_laminar`: specialize the laminarity premise to the existing shifted V41 dyadic lattice, with a common depth offset and injective finite index enumeration.
- `v23833_partial_le_full`, `v23833_cross_event`, `v23833_common_cut_charge`: every common first crossing lies either in an original individual superlevel event or in the superlevel event of the sum of truncated original maxima. The total first-root measure is bounded by this union's measure.

For fixed scores a(g,I), individual threshold T and joint threshold U, retain precisely the cells with no bad ancestor including themselves. The resulting hull maxima satisfy each m_g <= T and sum m_g <= U everywhere, not just at surviving uses. These candidates use actual measures and finite suprema, not empirical samples. They do not yet derive the logarithmic truncated-integral estimate from weak L1 and support measure, nor the stack and side-energy budgets, nor the short-block comparison. Consequently the small total relative length of all actual cuts for the manuscript's parameters and full Proposition 7.5 remain open.

## Checks

`python3 scripts/test_v23833_models.py`: 304 finite-tree cases, 11196 exact-rational assertions passed. Tests cover arbitrary sparse hulls, empty group and hull families, zero thresholds, triggering-cell deletion, caps within removed branches, weak L1, and event domination. They do not certify general proofs.

`python3 scripts/verify_v226.py --build-only`: exit 2 (all three static audits passed; Lean/Lake missing). `python3 scripts/certify_v23824.py --pdf <original PDF>`: exit 2 (hash matches; missing toolchain). No kernel checks occurred. 378 modules, 2467 theorem/lemma tokens (not verified proof count), 59/59 mapped and inventory-reviewed, 0/59 exact-statement/kernel certified. The general LSS inverse theorem, Proposition 2.3 and Theorem 1.1 remain open.

## Next

Derive truncated-maximal integral estimates with logarithmic support overhead, apply Markov to the joint cap, derive fixed randomized stacks and actual energy budgets, and connect these to the sparse charging and short-block comparison for (19). Complete the general inverse theorem, Gevrey chart and remaining analytical constructions before claiming full-paper proof. Run the pinned toolchain through GitHub Actions or a local environment and resolve actual compiler diagnostics.
