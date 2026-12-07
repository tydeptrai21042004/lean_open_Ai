# V238.38 — Spatial common inputs (uncompiled)

Manuscript p. 60, Lemma 7.4. New module `OpenAI086/Section07_08_Sides/SpatialCommonInputs.lean` uses the existing actual Bochner L² restrictions and local column-span projections.

- Restriction to a measurable subset is contractive; energy is monotone under inclusion.
- For one inner increment z = Z_v − Z_a, construct the common support as the union of all original selected r-cell regions; the input X is its restriction of z. Enlarge to the union of v-atoms meeting that support. This construction is fixed before later cuts.
- Derive locality of every layer on saturated unions from the actual local projection moment congruence and the stage decomposition. Refinement gives saturation at the later endpoint t as well. Consequently the restricted jump on any chosen r-cell union is the same using X or z.
- Apply the actual fixed-grid product-variation candidate once to X. Bound its norm by the enlarged endpoint-region norm of z. Sum over inner blocks of a fixed length without multiplying by the number of outer positions. The endpoint variation budget remains a hypothesis, as do the concrete inherited column refinement and use-cell saturation conditions.

13 proposed theorem bodies with axiom-audit requests. Not compiled. This is one component of the double-prefix argument, not full Lemma 7.4 or Equation (18). Selecting the binary grids in the full rolling construction, downstream certificates, bounded window overlap, and the global endpoint energy bound of Lemma 7.3 remain open. Complex randomization and integration, short-block comparison and the quantitative inverse theorem also remain open.

Verification: 1,766 exact rational assertions across 200 finite spatial models passed. These models use actual finite weighted-column projections with noncommuting layers, including empty selected sets and repeated grid endpoints. Python syntax check passed. All three static audits passed (383 modules, 2537 theorem/lemma tokens, no flagged tokens or dependency errors). Both build-only and certification commands exit 2 (Lean/Lake unavailable); no new certified results. Inventory review 59/59; exact statement and kernel certification 0/59. The manuscript SHA-256 matches the previous source. The main theorem declaration is still absent.
