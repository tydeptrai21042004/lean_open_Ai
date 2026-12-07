# V238.20 — proof development and remaining obligations

## Scope
Manuscript pp. 23–24, Lemma 4.9. The original PDF is matched to the repository by SHA-256. This increment uses the actual circle, Haar measure, cell averages and cyclic cube definitions, not a replacement finite proxy. All new Lean declarations are uncompiled candidates.

## Mathematical argument encoded
1. Let `P(z)=z/max(1,|z|)`. This is continuous, has modulus at most one, and for |w|≤1 the triangle inequality gives |w−P(z)|≤2|w−z|: indeed |z−P(z)|=max(|z|−1,0)≤|z−w|. This suffices without needing the sharper nonexpansive estimate.
2. Use `MemLp.exists_boundedContinuous_eLpNorm_sub_le` with L² tolerance ε/2, then clip the continuous approximation. Its L² error is at most ε. Because Haar measure is a probability measure, L¹ error is at most L² error. Haar integration on the period equals the ordinary period integral divided by 16.
3. Every bounded Borel measurable lift is integrable on each bounded interval. Apply V238.19's existing transfer theorem using the derived density candidate instead of an extra density premise.
4. On (0,16), the representative in (-1,15] equals x for x≤15 and x−16 otherwise. For j<L each open cell is in (0,1); for j≥L it is outside (0,1). Equality on open cells suffices for interval integrals, since endpoints are null. Thus the full-circle mesh means equal the exact cyclic zero extension of the first L means.
5. Apply convergence to both the input and the interval indicator. The existing candidate `v23814_indicator_positive` gives the strictly positive limiting denominator. Divide the two limits and use the eventual-order lemma to get the lower bound δ⁸/2 from a limiting ratio at least δ⁸.

## Dependencies and limitations
- The source is written against the pinned Lean/Mathlib project; the API names were checked against public Mathlib documentation, not compiled against the exact pinned revision. In particular regular-measure instance synthesis and elaboration of coercions need kernel validation.
- The measurable convergence theorem uses pointwise unit boundedness and Borel measurability. Passing from arbitrary Lebesgue measurable/a.e. bounded representatives and matching the manuscript's precise continuous U normalization remain to be explicitly checked.
- The eventual ratio bound is on the eighth power. Converting to the manuscript's U³ norm and applying the quantitative inverse theorem remain pending.
- Theorem 4.7 (LSS inverse theorem) is still an external abstract input. Concrete filtered nilmanifold, polynomial sequence, rational complexity and Malcev chart conversion remain to be formalized. Lemmas 4.4, 4.9–4.12, Sections 5–9 and Section 10 retain substantial proof obligations. The 59 item review is not proof certification.
- The new exact-rational tests verify finite examples and combinatorial identities, not theorem elaboration. In particular the indicator-count formula tested in Python is not asserted as a Lean theorem by this patch.

## Required next action
Run `python3 scripts/verify_v226.py --bootstrap --build-only` on a machine with network access and the pinned toolchain. Inspect `.verification/v226/build.log` and the requested axiom audit before treating any candidate as verified. Do not modify the toolchain pin or mark `paper_certified` true to bypass an error. Run the full regression pipeline after a successful kernel build.

Mathlib API references (public docs, potentially newer than pin):
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/ContinuousMapDense.html
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/LpSeminorm/CompareExp.html
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Fourier/AddCircle.html
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.html
