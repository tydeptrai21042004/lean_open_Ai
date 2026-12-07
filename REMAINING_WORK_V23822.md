# V238.22 — floor interpolation and correlation transfer (uncompiled)

## Manuscript reference
Pages 25–26: the floor interpolation avoids oscillation losses on the sampling mesh. With v=Ly, the enlarged chart is supposed to equal η({v})a(floor v). The correlation changes by at most 2ε, so ε≤κ/8 retains at least 3κ/4.

## New candidates
- `v23822_lift_term`, `v23822_floor_sum`, `v23822_floor_bound`: amplitude shift, lifted phase and exact finite lattice-sum collapse, unit bound. These operate on finite index sets containing the active terms; they do not construct a full enlarged V228Chart.
- `v23822_mesh_floor`, `v23822_cell_correlation`, `v23822_mesh_correlation`: open-cell identification and equality of the actual interval integral with the discrete average of actual cell means.
- `v23822_cutoff_error`, `v23822_cell_cutoff_defect`, `v23822_total_cutoff_defect`: actual integral error controlled by cutoff defect; two endpoint strips per cell give 2ε/L and total 2ε. Integrability hypotheses are explicit.
- `v23822_correlation_lower`, `v23822_transfer_correlation`: reverse triangle inequality and assembly of the conditional 3κ/4 lower bound.

## Testing
The exact-rational Python test checks phase algebra in dimensions 0–4, open floor selection at negative and positive arguments, exact mesh averages and endpoint mass with piecewise-linear cutoffs. The model cutoff is not asserted to be Gevrey. The test does not check Lean proof terms. Static source and target audits pass, but the pinned Lean/Lake executables are missing and GitHub DNS resolution fails. Build-only exit 2 is an environment blocker, not a compiler diagnosis.

## Remaining obligations
1. Obtain the pinned toolchain and repair all actual elaboration errors before claiming any kernel result.
2. Construct the concrete quantitative LSS witness (external Theorem 4.7), including the filtered nilmanifold, rational Malcev basis and polynomial orbit, or import a verified proof.
3. Prove quantitative Fejér approximation, coefficient extraction and rational height/Gevrey bounds, uniformly in orbit coefficients. Connect it to actual V228Chart atoms.
4. Prove sampled-atom parameter reduction mod denominator, construct the smooth cutoff and partition of unity with quantitative bounds, realize the lifted finite sum as a full enlarged V228Chart and verify its complexity, affine normalization, and measurable/integrable hypotheses. Then assemble Lemma 4.9.
5. Complete §§4.10–4.12, §§5–9 and §10; verify all 59 numbered statements and the main theorem unconditionally. Inventory reviewed is 59/59; exact-statement and kernel certification remain 0/59.
