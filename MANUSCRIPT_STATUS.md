# Status of the manuscript-level formalization

**Nothing below has been compiled.** "Written" means a complete Lean proof body with no
`sorry`, checked by hand and by name lookup against the pinned Mathlib source. Expect
compile errors to fix.

## Files in `OpenAI086/Manuscript/` (Mathlib only, independent of the older modules)

| File | Paper | Content |
|---|---|---|
| `Lemma42.lean` | Def. 4.1, Lemma 4.2 | chart atoms; exact conjugation, rescaling, translation (with `0 ≤ a₀ < P`) and product identities; period `P ≤ H^(d²)` |
| `Section4Identities.lean` | Lemmas 4.3-4.5, 6.1 | the exact algebra: return antisymmetry, effective quadratic identity, Lemma 4.4 splittings, Lemma 4.5 weights and phase identity, `c_i ξ_i ζ_i = -c_j ξ_j ζ_j ≠ 0` |
| `TagGraph.lean` | Section 6.1, Lemma 6.2 | ambient tag graph: edges persist (`close_scale`), are symmetric (`close_symm`); truncated graph distance with all `PathData` axioms (`dist_axioms`); `endpoints_of_dist` |
| `Lemma31.lean` | Section 3.1, Lemma 3.1 | spatial packing (Tonelli); packing of attempts `Σ roots ≤ |J|/(1-ρ)`; several stopping requirements |
| `Lemma35.lean` | Lemma 3.5 (1) | greedy cover by at most `d` intervals `[c, Rc]`; at most `d(log₂R+2)` dyadic bins |
| `Lemma35Extras.lean` | Lemma 3.5, rest | `log₂ R ≤ 5(d+1)³ log₂(2H)`; suprema of several evaluations; Euclidean norms with `h` coordinates (`R` becomes `R√h`) |
| `Lemma35Scales.lean` | Lemma 3.5 (2), (3) | at most `d(log₂R + log₂(β/α) + 1)` scales; `Σ_n max ≤ d(log₂R + 3)ε` |
| `Lemma48.lean` | Lemma 4.8 | mixed cube form; `|Λ(g)| ≤ ∏ ‖g_ω‖₂` on any abelian group with invariant measure, and on `T₁₆`; integrability; L² continuity (one-vertex Lipschitz bound); `‖g‖_U⁸ ≤ ‖g‖₂⁸` |
| `Lemma48Seminorm.lean` | Lemma 4.8 | cube Cauchy–Schwarz `|Λ(g)| ≤ ∏_ω ‖g_ω‖_U` (bounded measurable `g_ω`, finite invariant measure, and on `T₁₆`); face formula `Λ = ∫ A·B`; `‖f‖_U⁸ = ∫ |A|²` is a nonnegative real |
| `Lemma48Triangle.lean` | Lemma 4.8 | `‖·‖_U` is a seminorm: triangle inequality via the 2⁸-term expansion and cube Cauchy–Schwarz; homogeneity `‖cf‖_U = |c|‖f‖_U` |
| `Lemma48Interval.lean` | Lemma 4.8 | last clause: `‖g‖_U ≤ ‖g‖_{2,[0,1)}` for `g` supported in `[0,1)`, extended to `T₁₆` (`C = 1`); `‖f‖_U ≤ ‖f‖₂` |
| `Lemma48L2.lean` | Lemma 4.8 on `L²` | continuity `|‖g‖_U⁸−‖f‖_U⁸| ≤ 8‖g−f‖₂M⁷`; a.e. invariance; truncation; triangle inequality for all `L²` functions; `NU`, `N1` as seminorms on `Lp ℂ 2 μ`, `N1 ≤ ‖·‖₂` |
| `Lemma21_411.lean` | §2 form `H_I`; Lemma 2.1 at `(1,1,∞,∞)`; Lemma 4.11 second bound | `|H_I| ≤ W B² |b−a|⁻¹ ‖z_a‖_{1,I}‖z_b‖_{1,I}` for any two distinct slots; the change of variables `∫∫ f(x+jt)g(x+it) = |i−j|⁻¹ ∫f ∫g` |
| `Lemma411.lean` | Lemma 4.11, first bound (circle form) | `|∫∫ R(x)g(x+αt)b(x+βt)c(x+γt)| ≤ ‖R‖₂‖g‖_U‖b‖_∞‖c‖_∞` on any abelian group with invariant probability measure preserved by nonzero integer multiplication, and on `T₁₆`; three Cauchy–Schwarz steps, rescaling to `‖g‖_U⁸` |
| `Lemma411Reduction.lean` | Lemma 4.11, first bound: reductions | slot reduction `R(x+jt)… = Φ_{i-j,k-j,ℓ-j}`; characters preserve `‖·‖₂`, `‖·‖_∞`, `‖·‖_U`; `χ₁(x)χ₂(t)` distributed over slots 0, 1; bound `(∑|a_m|)‖R‖₂‖g‖_U‖b‖_∞‖c‖_∞` for a trigonometric kernel |
| `Lemma411Series.lean` | Lemma 4.11, first bound | absolutely convergent kernel series `∑' a_m χ₁ₘ(x)χ₂ₘ(t)`; extension to all `R, g ∈ L²` by truncation (`Lam_L2`) |
| `Lemma411Local.lean` | Lemma 4.11, first bound, for `H_I` | `HI_scale` (normalizing `I`), `HI_eq_circle` (`H = 256 ×` the form on `T₁₆²`), Fourier characters distributed over slots, `HI_first_bound` |
| `KernelFourier.lean` | Lemma 4.11, first bound | the kernel's double Fourier series: coefficients `≤ q(m)q(n)D` by two integrations by parts in each variable, convergence on the box, rescaling; `lemma_4_11_first` on any interval, with no series hypothesis |
| `Main.lean` | Theorem 1.1, conditional | `theorem_1_1 : LengSahSawhney → Remaining → V41FullMainGoal`; `Remaining` is the single open obligation; `lemma_4_11_native` for the project's own kernels and forms |
| `Lemma410.lean` | Lemma 4.10 | the Hahn–Banach decomposition `f = ∑c_νφ_ν + u + v`, `∑|c_ν| ≤ M`, `‖u‖_U ≤ σ`, `‖v‖₁ ≤ 2σ`, in a real Hilbert space with Lemma 4.9 as the dual-form hypothesis |
| `Lemma49Telescope.lean` | Lemma 4.9 (p. 23) | eight-factor telescoping `|‖g‖_U⁸ − ‖b‖_U⁸| ≤ 8‖g − b‖_{L¹}` for 1-bounded functions, on invariant probability groups and `T₁₆` |
| `Lemma49Cells.lean` | Lemma 4.9 (pp. 23, 26) | cell averages `g_L`; `L⁻¹∑|g_L − b_L| ≤ ‖g − b‖_{L¹[0,1)}`; exact cell averaging `∫₀¹ g(y)a(⌊Ly⌋) = L⁻¹∑ g_L(k)a(k)` |
| `Lemma49Floor.lean` | Lemma 4.9 (p. 25) | exact floor interpolation `A(v) = η({v})·a(⌊v⌋)` for the enlarged atom, incl. the phase identity |
| `Lemma49Wrap.lean` | Lemma 4.9 (p. 23) | no wraparound: lifts `|h_j| ≤ 1`, vertices in `[−3,4]`, and reduction mod 16 lands in `[0,1)` exactly when the vertex does |
| `Lemma410Dual.lean` | Lemma 4.10 (p. 26) | the `L¹`-duality bound: `Re∫conj(v)h ≤ 1` on the `L¹` ball of radius `σ` (bounded test functions) gives `|h| ≤ σ⁻¹` a.e.; hence `σh` is 1-bounded |
| `Lemma410L2.lean` | Lemma 4.10 on `L²` | `decomposition_L2`: the decomposition in `Lp ℂ 2 μ`, with Lemma 4.9 as the hypothesis "`‖g‖_∞ ≤ 1`, `‖g‖_U > σ²` ⟹ `|⟪g,φ⟫| ≥ κ` for some atom" |
| `Lemma412Tails.lean` | Lemma 4.12 (pp. 27–28) | clipping tails `∫_{f>B} f^a ≤ B^{a−b}∫f^b`; the `h` and `u, v` tails; exponent identities; the choice of `B`; the `3δ/4` lower bound |
| `Gevrey.lean` | Def. 4.1, Lemma 4.2 with bounds | Gevrey class `Gev` closed under products, conjugation, affine maps; cutoffs with integer translates summing to one; `Cx g H a` (complexity at most `H`); `Cx.conj`, `Cx.scale`, `Cx.mul` (`4HK`), `translate_exists`; supremum bound `Cx.eval_bound` |
| `Lemma45.lean` | Lemma 4.5, one atom | `fourier_expansion`, `phase_split`, `inner_sum`, `lattice_split`, `lemma_4_5_one`: exact expansion with shell mass `O(T^-q)` for every `q` |
| `Lemma45Pair.lean` | **Lemma 4.5** | `lemma_4_5`: two atoms in distinct slots; mass at most `D T^-100`, factor complexity at most `D T²`, `D` quasipolynomial in `H` (`mass_quasi`, `facC_quasi`) |
| `Lemma410Interval.lean` | Lemma 4.10 on `[a, a+r)` | `lemma_4_10_interval`: the decomposition at every point of the interval, finite combination, from Lemma 4.9 on `[0,1)` (`Inverse49`) for any class `𝒜` of bounded measurable functions stable under unimodular constants |
| `Lemma46.lean` | Lemma 4.6, first assertion | the bilinear form in slots `a, b` with kernel `w(x,t)Q(t)` is at most `16 Cq² D A_r ‖f_a‖₂‖f_b‖₂`, on any interval; convolution on `T₁₆` diagonalized by Parseval |
| `Lemma412.lean` | Lemma 4.12 | `chain`: everything after clipping, from two decompositions to one large moment of `R`, with Lemmas 4.10, 4.11, 4.5, 4.6 as named hypotheses; quasipolynomial bounds closed under products and composition (`qp_mul`, `quasiBound_comp`); `final_budget` |
| `Prop93.lean` | Proposition 9.3 (p. 89) | `group_sum` (`∑_G ∏ m_i^{β_i} ≤ ∏ (∑_G m_i)^{β_i}`), `interpolate`, and `core_groups`: the group sum from both inequalities of (34) |
| `Lemma57Bands.lean` | Lemma 5.7, Proposition 5.8 | dyadic band summation `∑_{A_I≤δ} A_I ≤ ∑_n 2^{−n}δ F(δ/2^{n+1})`; `min(η, ∑a_j) ≤ ∑ min(η, a_j)` |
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
* `TagGraph.dist` is the graph distance of Section 6.1, truncated at `K` (value `K+1` means
  far). Use it as the `d` field of `Mask.PathData` via `dist_axioms`.
* Lemma 3.5 is complete: parts (1)-(3), the explicit `log₂ R ≤ 5(d+1)³ log₂(2H)`, and both
  additions. Sums over `n ∈ ℤ` are stated for every finite set of `n`.

* Lemma 4.8, seminorm part: proved for bounded measurable functions (the paper only uses
  `‖·‖_U` for bounded functions). The norm is `unorm μ f = |gowers8 μ f|^{1/8}`, and
  `gowers8_nonneg` shows the eighth power is a nonnegative real number.
* Lemma 4.8, last clause: the extension to `T₁₆` is `AddCircle.liftIoc 16 0 g`; its
  measurability is a hypothesis. The affine normalization of a general `I` to `[0,1)` is
  not yet written.
* Lemma 4.11 (`Lemma411.lean`): inputs `g, b, c` are bounded and measurable, `R` only
  measurable; the coefficients are `α = i-j, β = k-j, γ = ℓ-j`, and the proof uses
  `α ≠ 0`, `α ≠ γ`, `α ≠ β`. On `T₁₆` the integer dilations come from
  `Measure.measurePreserving_zsmul`; `MeasurableConstSMul ℤ` is an instance argument.
* `H_I` (p. 4) is written with an iterated Bochner integral `∫ x, ∫ t`. Lemma 4.11's second
  bound uses only `|w_I| ≤ W` and the support condition (admissibility (1), without the margin).
* Lemma 4.8 on `T₁₆` (`cube_L2_circle`) takes the Borel measurability instances of
  `AddCircle 16` and negation invariance of `haarAddCircle` as instance arguments; Mathlib
  should supply them by instance search (compact abelian group, regular Haar measure).

## Repairs to the older files
* Wrong names found by a namespace-aware check: `ofReal_norm'` (multiplicative) is now
  `ofReal_norm`; `zero_le _` is now `zero_le` (implicit argument), also in six older files;
  `le_or_lt` is now `le_or_gt`; `SecondCountableTopology` is in the root namespace.
* `λ`, `Σ` renamed to `lam`, `Sig`; `add_le_add_left/right` exchanged; renamed lemmas.
* New: `Finset.prod_le_prod` now means the ordered-monoid version. Uses with a nonnegativity
  argument are now `prod_le_prod₀` / `prod_le_one₀`.

## Suggested build order
    lake build OpenAI086.Manuscript.Theorem47
    lake build OpenAI086.Manuscript.Lemma42
    lake build OpenAI086.Manuscript.Lemma48
    lake build OpenAI086.Manuscript.Lemma48Seminorm
    lake build OpenAI086.Manuscript.Lemma48Triangle
    lake build OpenAI086.Manuscript.Lemma48Interval
    lake build OpenAI086.Manuscript.Lemma48L2
    lake build OpenAI086.Manuscript.Lemma21_411
    lake build OpenAI086.Manuscript.Lemma411
    lake build OpenAI086.Manuscript.Lemma411Reduction
    lake build OpenAI086.Manuscript.Lemma411Series
    lake build OpenAI086.Manuscript.Lemma411Local
    lake build OpenAI086.Manuscript.KernelFourier
    lake build OpenAI086.Manuscript.Main
    lake build OpenAI086.Manuscript.Lemma412
    lake build OpenAI086.Manuscript.Lemma46
    lake build OpenAI086.Manuscript.Gevrey
    lake build OpenAI086.Manuscript.Lemma45Pair
    lake build OpenAI086.Manuscript.Lemma410Interval
    lake build OpenAI086.Manuscript.Prop93
    lake build OpenAI086.Manuscript.Lemma410
    lake build OpenAI086.Manuscript.Lemma49Telescope
    lake build OpenAI086.Manuscript.Lemma49Cells
    lake build OpenAI086.Manuscript.Lemma49Floor
    lake build OpenAI086.Manuscript.Lemma49Wrap
    lake build OpenAI086.Manuscript.Lemma410Dual
    lake build OpenAI086.Manuscript.Lemma410L2
    lake build OpenAI086.Manuscript.Lemma412Tails
    lake build OpenAI086.Manuscript.Lemma57Bands
    lake build OpenAI086.Manuscript.Section4Identities
    lake build OpenAI086.Manuscript.Lemma85_86
    lake build OpenAI086.Manuscript.Lemma64
    lake build OpenAI086.Manuscript.Lemma63Budget
    lake build OpenAI086.Manuscript.Lemma63Prob
    lake build OpenAI086.Manuscript.Cramer
    lake build OpenAI086.Manuscript.RationalProjection
    lake build OpenAI086.Manuscript.Lemma62
    lake build OpenAI086.Manuscript.TagGraph
    lake build OpenAI086.Manuscript.Lemma82
    lake build OpenAI086.Manuscript.Lemma31
    lake build OpenAI086.Manuscript.Lemma35
    lake build OpenAI086.Manuscript.Lemma35Scales
    lake build OpenAI086.Manuscript.Lemma35Extras
    lake build OpenAI086.Manuscript.Lemma83Final
    lake build OpenAI086.Manuscript.Lemma84_810
    lake build OpenAI086

## What the older files already contain
Found by listing every named goal in the project and what proves it. The older files have never
been compiled either (their own records say 0/59 results certified).

| Paper | Older declaration | Status |
|---|---|---|
| 2.1, 2.4 | `v23829_lemma21_candidate`, `v23829_lemma24_candidate` | complete candidates |
| 2.3 => 1.1 | `v220_full_main_of_base_expansion` | complete, from the one premise `V219ExpansionInput` |
| 3.1, 3.2, 3.3 | `v43_lemma31`, `v23830_lemma32_candidate`, `v23829_lemma33_candidate` | complete candidates |
| 4.8 | `v23824_lemma48_candidate` | complete candidate; the `Lemma48*` files here prove the same results independently |
| 4.9 | `PaperInverse*`, `PaperCubeMeshLimit`, `PaperCubeInterval` | mesh limit, denominators, floor transfer, coordinates; no final assembly. Overlaps `Lemma49*` here |
| 7.1 | `v103_mixed_maximal_goal` | from two cited theorems taken as hypotheses (weighted maximal theorem, extrapolation) |
| 8.5, 8.6 | `v23827_lemma85_real_candidate`, `v23829_lemma86_real_candidate` | 8.6 is a corrected statement (terminal inclusion made explicit) |
| 9.1 | `v208_sparse_mass_candidate` | complete candidate |
| 9.2 | `v210_core_pair_mass`, `v210_core_side_mass`, `v210_powered_count_candidate` | the counting; deriving the tests from the analysis is open |
| 9.3 | `v211_*`, `v23831_core_spatial_min` | amplitude and spatial steps; no final assembly |

The files `PaperTargets/Section4.lean` to `Section9.lean` are finite toy models, not the paper's statements.

## Remaining work, in dependency order
1. Lemma 4.3: the Fourier packing and geometry-of-numbers steps (its exact algebra is done).
   Lemma 4.6: the first assertion is done (`lemma_4_6_first`); the second needs 4.3 and 4.4.
   Lemma 4.4: nearly all of it is in the older `Section04_QuadraticCharts/ExactPhaseSplitting.lean`
   (3876 lines, uncompiled): `v23619_actual_restore`, `v23620_family_truncation`, and so on.
   Lemma 4.2 is done for charts on the line; the same statement for multivariable charts
   (`θy` replaced by `Vz`) is not written out. Lemma 4.5 is done (`lemma_4_5`).
   Lemma 4.8 is done (mixed L² estimate, L² continuity, cube Cauchy-Schwarz, seminorm,
   the bound by `‖g‖_{2,[0,1)}`), for bounded measurable functions.
   Lemma 4.11: both bounds are done (`HI_two_L1`; `lemma_4_11_first`, `lemma_4_11_native`).
   Lemma 2.1: `Lemma21_411.lean` has one endpoint; the full lemma is the older `v23829_lemma21_candidate`.
2. Lemma 6.1 (analytic part); then Lemmas 6.5-6.9.
3. Lemma 4.9 from `LengSahSawhney`. Lemma 4.10 is done on an interval, given 4.9; still to do:
   show that bounded chart atoms form a `Class` (measurability of `Atom.eval`). Lemma 4.12: the clipping
   and the chain are done; to finish, supply the hypotheses of `chain` for `H_I` (needs 4.6
   and 4.9) and the clipping error from Lemma 2.1.
4. Lemma 9.1: `v208_sparse_mass_candidate : V116SparseMassGoal` (older files) was compared with
   pp. 81-82. All five conditions, the reserves, `ℓ`, and the bound `CℓL²⁹δ^{1/2080}M²` agree.
   Its 327 project dependencies contain no `sorry`, axiom or extra premise. Uncompiled.
   The header of `SparseAssembly.lean` predates it. 9.2: both parts of (34) are proved for abstract data;
   constructing that data (Fourier tests, side budgets by Parseval) is open. 9.3: interpolation, group sum, amplitude-gap
   sums and the final minimum are done separately; the expansion (33), the pair ordering, the
   frequency-band sum and the assembly are open.
5. Section 5; Section 7; Lemmas 8.1, 8.7-8.9, 8.11, 8.12.
6. Section 10, giving Theorem 1.1 conditional on `LengSahSawhney`.

The older candidates for Section 3 (including Lemma 3.5) still need to be compared with the
printed statements.
