# V238.29 — statement gates, real cardinality caps and denominator construction

All new Lean proof bodies are uncompiled. The original manuscript hash matches the supplied PDF. No result is promoted to semantic or kernel certification.

- Lemma 2.1 (p.4): quantify the admissibility constants and reuse the actual vector-valued analytic bound; register an independent gate.
- Lemma 2.4 (pp.5–6): package the two actual outer reductions. The uniform-local-to-main implication uses the fixed admissibility constants of the existing kernel reconstruction. Its hypotheses remain open, as stated in the manuscript's implications.
- Lemma 3.3 (pp.8–9): register the actual bounded rows and nested submodule projections, add the second displayed upper bound with exponent 2m and the empty-product identity. The family is indexed by naturals and only its first m terms are used.
- Lemma 8.6 (p.70): real M reduces to floor(M), and floor(log_1.1 floor(M)) is at most floor(log_1.1 M), not necessarily equal. This transfers the corrected theorem with unchanged harmonic factor. The terminal inclusion P[N,h] ⊆ C[N,h] remains explicit; the printed theorem is not certified.
- Lemma 4.9 (p.25): derive a positive denominator P from the rational height of all d² entries, P ≤ H^(d²), and construct an integer matrix K with K=P C. Then the existing parameter-reduction candidate preserves integer samples without a separate denominator assumption. This does not construct the enlarged Gevrey chart or prove the general external inverse theorem.

## Tests and limits

16,428 exact finite checks passed. Source graph, target inventory and 59-item gap review audits passed. Both build-only and certification pipelines exit 2 before elaboration because Lean/Lake are absent. Nine numbered targets have registered gates, seven of these have existing proof candidates (one is the corrected Lemma 8.6); the main and inverse theorem remain open. No semantic review is automatically granted by the script. The entire later analytic chain and normalized absorption remain unresolved. No change to the pinned toolchain.

Run `python3 scripts/test_v23829_models.py`, `python3 scripts/verify_v226.py --bootstrap --build-only`, and `python3 scripts/certify_v23824.py`. Strict `--require-all` is intentionally fail-closed. 
