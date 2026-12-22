# Status of the manuscript-level formalization

**Nothing below has been compiled.** "Written" means a complete Lean proof body with no
`sorry`, checked by hand and by name lookup against the pinned Mathlib source. Expect
compile errors to fix.

## Files in `OpenAI086/Manuscript/` (Mathlib only, independent of the older modules)

| File | Paper | Content |
|---|---|---|
| `Lemma42.lean` | Def. 4.1, Lemma 4.2 | chart atoms; exact conjugation, rescaling, translation (with `0 ≤ a₀ < P`) and product identities; period `P ≤ H^(d²)` |
| `Section4Identities.lean` | Lemmas 4.3-4.5, 6.1 | the exact algebra: return antisymmetry, effective quadratic identity, Lemma 4.4 splittings, Lemma 4.5 weights and phase identity, `c_i ξ_i ζ_i = -c_j ξ_j ζ_j ≠ 0` |
| `Theorem47.lean` | Theorem 4.7 | **the one named hypothesis** `LengSahSawhney` (a definition, not an axiom) |
| `Cramer.lean` | pp. 14, 66, 68 | quantitative Cramer rule through Gram matrices |
| `RationalProjection.lean` | pp. 18, 41 | orthogonal projection onto a rational subspace, height and right-inverse bound |
| `Lemma62.lean` | Lemma 6.2 | endpoint bounds along a path; explicit height `pathH`, `log pathH` polynomial |
| `Lemma63Budget.lean` | Lemma 6.3 | at most `d0^8` changes; nonincreasing colours below `d0^30`; link to Lemma 6.4 |
| `Lemma63Prob.lean` | Lemma 6.3 | delays, probability 1/64, union bound, small exceptional set |
| `Lemma64.lean` | Lemma 6.4 | inclusion, neighbour closure and short path, separation |
| `Lemma82.lean` | Lemma 8.2 | exceptional blocks (at most `4d`) and tiny spans |
| `Lemma83.lean` | Lemma 8.3 | descent and number of discarded heights, with `CramerExp` as a hypothesis |
| `Lemma83Final.lean` | Lemma 8.3 | proves `CramerExp`; full height stabilization (`height_stabilization`) |
| `Lemma84_810.lean` | Lemmas 8.4, 8.10 | all assertions, equation (25) |
| `Lemma85_86.lean` | Lemmas 8.5, 8.6 | both, 8.6 exactly as printed |

## Theorem 4.7
`LengSahSawhney : Prop` states: there is one constant `C` such that every 1-bounded `f` on an
interval of length `L` with Gowers `U^3` norm at least `d` correlates with a degree-two
nilsequence whose data are at most `quasiBound C d`. The final theorem should have the form
`theorem main (h : LengSahSawhney) : ...`.

The older inputs `V51LSSExternalInput` and `V200UniformLSSInput` must not be used for this.
Their conditions (such as `isDegreeTwoFilteredNilmanifold`) are arbitrary propositions chosen
by the witness, and constants may depend on `f`, so they are true for trivial reasons and
carry no information. These files still use them and have to be moved to `LengSahSawhney`:
* `Versioned/PaperV51LSSExternalInterface.lean`
* `Section04_QuadraticCharts/UniformInverseContract.lean`
* `PaperProofs/PaperInverseMeshInput.lean`

## Modelling choices and explicit hypotheses
* Lemma 6.2: curvature entries of the tags are at most `H` in size; an edge is the splitting
  (2) at height `H`. Norms are coordinate maxima.
* Lemma 6.3, `exceptional_roots`: the failure sets are assumed measurable (they are finite
  unions of cells in the application) and admission indices on each path are sent injectively
  to the vertices of a finite tree. The bound does not depend on the depth or tree size.
* Lemma 6.3 assumes `d0 >= 1000 log(2D)` and `d0` large, as the paper does.
* Lemma 6.4: `d_s` is the graph distance truncated at a finite height.
* Lemma 8.4/8.10: (25) assumes the slope-oscillation bound stated on p. 67.
* Lemma 8.6: the printed sum uses `P N h ⊆ C N h`, which is only given for `i < N`. The
  statement is true and proved; the last position needs a separate argument.
* The Lemma 6.4 graph metric and the edges of Lemma 6.2 are not yet connected: the graph
  distance `d_s` built from `Close` edges still has to be defined (goes with Lemma 6.1).

## Repairs to the older files
* `λ`, `Σ` renamed to `lam`, `Sig`; `add_le_add_left/right` exchanged; renamed lemmas.
* New: `Finset.prod_le_prod` now means the ordered-monoid version. Uses with a nonnegativity
  argument are now `prod_le_prod₀` / `prod_le_one₀`.

## Suggested build order
    lake build OpenAI086.Manuscript.Theorem47
    lake build OpenAI086.Manuscript.Lemma42
    lake build OpenAI086.Manuscript.Section4Identities
    lake build OpenAI086.Manuscript.Lemma85_86
    lake build OpenAI086.Manuscript.Lemma64
    lake build OpenAI086.Manuscript.Lemma63Budget
    lake build OpenAI086.Manuscript.Lemma63Prob
    lake build OpenAI086.Manuscript.Cramer
    lake build OpenAI086.Manuscript.RationalProjection
    lake build OpenAI086.Manuscript.Lemma62
    lake build OpenAI086.Manuscript.Lemma82
    lake build OpenAI086.Manuscript.Lemma83Final
    lake build OpenAI086.Manuscript.Lemma84_810
    lake build OpenAI086

## Remaining work, in dependency order
1. Analytic parts of Lemmas 4.2-4.6: Gevrey bounds for the new amplitudes (4.2), the Fourier
   packing and geometry-of-numbers steps of 4.3, the Fourier expansion with tails (4.4),
   the separated expansions (4.5, 4.6). The exact algebra of all of these is done.
   Lemma 4.8 (cube Cauchy-Schwarz on the circle).
2. Lemma 6.1 and the graph distance; then Lemmas 6.5-6.9.
3. Theorem 4.8, Lemmas 4.9-4.12, from `LengSahSawhney`.
4. Lemma 9.1: compare the existing candidate line by line with p. 81; then 9.2, 9.3.
5. Section 5; Section 7; Lemmas 8.1, 8.7-8.9, 8.11, 8.12.
6. Section 10, giving Theorem 1.1 conditional on `LengSahSawhney`.

The older candidates for Section 3 (including Lemma 3.5) still need to be compared with the
printed statements.
