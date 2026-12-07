# V238.21 — actual inverse mesh input (uncompiled candidates)

## Scope and mathematical argument

The original manuscript, pp. 22–23, defines the continuous U norm by the raw Haar cube, with no interval-indicator denominator. Its discrete U³[L] is normalized by that denominator. This patch bridges those two definitions, rather than imposing a lower bound on the normalized limit as an extra premise.

1. For an a.e. strongly measurable real input f with |f|≤1 a.e., choose a Borel representative and clip radially. The result is pointwise unit bounded and equals f a.e.
2. The circle representative map pulls back real null sets to Haar null sets: enlarge a null set to a measurable null hull, use the measure identity for the fundamental domain (-1,15], then use monotonicity. Hence the actual circle extension respects a.e. equality. Every interval cell mean also respects a.e. equality, by congruence of the interval integral.
3. Transfer the pointwise measurable convergence theorem of V238.20 to the actual a.e. input. The cube product is invariant under a.e. equality by its eight measure-preserving vertex maps, already developed in V238.13. The raw Haar cube equals U^8 by the existing diagonal power theorem.
4. The limiting indicator cube D satisfies 0<D≤1 (positivity from V238.14, upper bound from probability Haar and unit boundedness). Thus if U(f)≥δ>0, the limiting ratio is U(f)^8/D≥δ^8. Convergence gives the eventual discrete ratio bound δ^8/2. In particular this is at least (δ/2)^8, the input threshold used by V200UniformLSSInput. The cell means are unit bounded.
5. Applying the external uniform inverse contract at a sufficiently large mesh returns a discrete witness with uniform complexity parameters, conditional on that contract. The constants C,p are quantified before the individual f and δ. The model and its structural predicates are still abstract; no chart atom is returned.

## Tests and limitations

`python3 scripts/test_v23821_models.py` checks threshold conversion and exact finite cubes on nonconstant real-valued inputs. These checks do not verify null-set measure arguments, Lean elaboration, the LSS theorem or a general inverse theorem. Public Mathlib API documentation was consulted, but the pinned revision could not be compiled. `python3 scripts/verify_v226.py --build-only` passes static audits, then exits 2 because Lean/Lake are missing.

## Next unresolved obligations

- Kernel-check the full dependency chain, including V238.17–V238.21; repair elaboration or mathematical errors without changing the pin.
- Match the exact discrete interval norm and the external LSS theorem with concrete filtered nilmanifolds, quantitative Lipschitz/complexity bounds and polynomial orbits (the existing external contract has abstract predicates and is not a proof).
- Complete the quantitative Malcev coordinate and Fourier/Fejér conversion into bounded chart atoms, including Gevrey bounds, rational heights, and uniform coefficient sum.
- Complete exact sampled-atom floor interpolation and integral correlation transfer with controlled endpoint cutoff error, then affine normalization to arbitrary intervals.
- Complete the remaining chart estimates, decomposition, detection, actual analytical estimates in §§5–9, and final parameter absorption in §10. Independently audit statement fidelity of all 59 items and the unconditional main theorem.

The manuscript cites Theorem 4.7 as external. A fully unconditional Lean result requires a verified import or a full formal proof of that external input. A conditional formalization may instead state that dependency explicitly, but must not be advertised as unconditional. Inventory review remains 59/59 and certification remains 0/59.
