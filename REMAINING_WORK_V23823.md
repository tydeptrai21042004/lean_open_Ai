# V238.23 remaining work

Manuscript page 25: actual `V228Chart` parameter reduction candidates preserve integer samples, original complexity, and samplewise boundedness. The proof uses the common positive integer denominator P and integer matrix K = P C as supplied witnesses. It also bounds the lifted horizontal support by R+P. Exact arithmetic tests are not kernel verification.

- Prove existence and quantitative bound P ≤ H^(d²) directly from rational height witnesses.
- Construct the enlarged Fin(d+2) rational matrix, orbit and amplitude and prove its actual full lattice sum equals the floor interpolant. Previous V238.22 only assembles finite sums.
- Construct Gevrey endpoint cutoff and partition of unity, prove derivative bounds with constants independent of L, and establish complexity after lifting and scaling.
- Prove quantitative Fejér approximation and nilsequence-to-chart conversion using actual filtered nilmanifolds; resolve the external Leng–Sah–Sawhney theorem.
- Complete Lemma 4.9 and subsequent manuscript estimates and final absorption.
- Compile the pinned Lean/Mathlib project and audit dependencies and exact statements. Full certification remains 0/59; inventory reviewed 59/59.
