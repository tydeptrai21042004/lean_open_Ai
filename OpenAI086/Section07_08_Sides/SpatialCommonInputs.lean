import OpenAI086.Section07_08_Sides.FixedSideStacks
import OpenAI086.PaperProofs.PaperV98CompressionColumnEnergy

/-! Lemma 7.4, p. 60: common spatial inputs for one inner block and
all selected outer positions. Actual Bochner restrictions, genuine local
column projections, and an energy charge to a single enlarged endpoint
region. The endpoint variation budget of Lemma 7.3 and the actual
catalogue/certificate construction are not proved by this module. -/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators

section Spatial
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- A smaller restriction costs no more squared L² energy. -/
theorem v23838_restrict_energy_mono (μ : Measure Ω) (S V : Set Ω)
    (hS : MeasurableSet S) (hV : MeasurableSet V) (hsub : S ⊆ V)
    (z : Lp H 2 μ) :
    ‖v23RestrictL2 μ S hS z‖^2 ≤ ‖v23RestrictL2 μ V hV z‖^2 := by
  have hi : Integrable (fun x => ‖z x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp z).1).mp (Lp.memLp z)
  rw [v111_restrict_energy, v111_restrict_energy, ← integral_indicator hS,
    ← integral_indicator hV]
  apply integral_mono_ae (hi.indicator hS) (hi.indicator hV)
  filter_upwards [] with x
  by_cases hx : x ∈ S
  · simp [hx, hsub hx]
  · by_cases hv : x ∈ V <;> simp [hx, hv, sq_nonneg]

/-- Restricting a fixed position to its original uses is contractive. -/
theorem v23838_restrict_contract (μ : Measure Ω) (S : Set Ω)
    (hS : MeasurableSet S) (z : Lp H 2 μ) : ‖v23RestrictL2 μ S hS z‖ ≤ ‖z‖ := by
  have hi : Integrable (fun x => ‖z x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp z).1).mp (Lp.memLp z)
  have h : ‖v23RestrictL2 μ S hS z‖^2 ≤ ‖z‖^2 := by
    rw [v111_restrict_energy, v98_L2_norm_sq_integral μ z, ← integral_indicator hS]
    apply integral_mono_ae (hi.indicator hS) hi
    filter_upwards [] with x
    by_cases hx : x ∈ S <;> simp [hx, sq_nonneg]
  nlinarith [norm_nonneg (v23RestrictL2 μ S hS z), norm_nonneg z]

/-- Two actual L² functions agreeing on S have identical restrictions. -/
theorem v23838_restrict_congr (μ : Measure Ω) (S : Set Ω) (hS : MeasurableSet S)
    (z w : Lp H 2 μ) (he : ∀ᵐ x ∂μ, x ∈ S → z x = w x) :
    v23RestrictL2 μ S hS z = v23RestrictL2 μ S hS w := by
  apply Lp.ext
  filter_upwards [v23_restrict_ae μ S hS z, v23_restrict_ae μ S hS w, he] with x hz hw hx
  rw [hz,hw]
  by_cases hm : x ∈ S <;> simp [hm, hx]

/-- A single common support is the union of the original selected r-cells.
It is chosen before later cuts and does not depend on the current outer row. -/
def v23838CommonSupport {I : Type*} (S : Finset I) (U : I → Set Ω) : Set Ω :=
  ⋃ i ∈ S, U i

theorem v23838_common_measurable {I : Type*} (S : Finset I) (U : I → Set Ω)
    (hU : ∀ i, MeasurableSet (U i)) : MeasurableSet (v23838CommonSupport S U) := by
  exact MeasurableSet.biUnion_finset S (fun i _ => hU i)

theorem v23838_common_contains {I : Type*} (S : Finset I) (U : I → Set Ω)
    (i : I) (hi : i ∈ S) : U i ⊆ v23838CommonSupport S U := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi,hx⟩⟩

theorem v23838_common_subset {I : Type*} (S : Finset I) (U : I → Set Ω)
    (V : Set Ω) (h : ∀ i ∈ S, U i ⊆ V) : v23838CommonSupport S U ⊆ V := by
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨his,hix⟩ := Set.mem_iUnion.mp hi
  exact h i his hix

/-- Actual endpoint enlargement: union of v-atoms meeting the common
support. Every such atom contains a point of an original r-use cell. -/
def v23838EndpointHull {A : Type*} (label : Ω → A) (S : Set Ω) : Set Ω :=
  ⋃ a : A, ⋃ _ : (∃ x ∈ S, label x = a), {y | label y = a}

theorem v23838_endpoint_hull {A : Type*} [Fintype A] (label : Ω → A)
    (hm : ∀ a, MeasurableSet {y | label y = a}) (S : Set Ω) :
    MeasurableSet (v23838EndpointHull label S) ∧ S ⊆ v23838EndpointHull label S := by
  classical
  constructor
  · unfold v23838EndpointHull
    apply MeasurableSet.iUnion
    intro a
    by_cases h : ∃ x ∈ S, label x = a
    · simpa [h] using hm a
    · simp [h]
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨label x, Set.mem_iUnion.mpr ⟨⟨x,hx,rfl⟩,rfl⟩⟩
end Spatial

section Locality
variable {Ω H A I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

/-- All layers of the local product respect a saturated union of atoms.
Use the existing actual stage-product formula and refit moment congruence. -/
theorem v23838_stage_local (μ : Measure Ω) (label : Ω → A)
    (F : ℕ → A → I → Ω → H) (hF : ∀ k a i, MemLp (F k a i) 2 μ)
    (hs : ∀ k a i x, label x ≠ a → F k a i x = 0)
    (S : Set Ω) (hsat : ∀ x ∈ S, ∀ y, label y = label x → y ∈ S)
    (z w : Lp H 2 μ) (he : ∀ᵐ x ∂μ, x ∈ S → z x = w x) (m : ℕ) :
    ∀ᵐ x ∂μ, x ∈ S →
      v1101LocalProduct (fun k => v44L2Columns μ
        (fun p : A × I => F k p.1 p.2) (fun p => hF k p.1 p.2)) z m x =
      v1101LocalProduct (fun k => v44L2Columns μ
        (fun p : A × I => F k p.1 p.2) (fun p => hF k p.1 p.2)) w m x := by
  induction m with
  | zero => exact he
  | succ k ih =>
    let G := fun u : Lp H 2 μ => v1101LocalProduct (fun j => v44L2Columns μ
      (fun p : A × I => F j p.1 p.2) (fun p => hF j p.1 p.2)) u k
    have hh (a : A) (ha : ∃ x ∈ S, label x = a) :
        v44Projection (v44L2Columns μ (F k a) (hF k a)) (G z) =
        v44Projection (v44L2Columns μ (F k a) (hF k a)) (G w) := by
      obtain ⟨x,hx,hxa⟩ := ha
      apply v1101_local_refit_congr μ {y | label y = a} (F k a) (hF k a) (hs k a)
      filter_upwards [ih] with y hy hya
      exact hy (hsat x hx y (hya.trans hxa.symm))
    filter_upwards [v1101_stage_projection_ae μ label (F k) (hF k) (hs k) (G z),
      v1101_stage_projection_ae μ label (F k) (hF k) (hs k) (G w)] with x hz hw hx
    change v44Projection (v44L2Columns μ (fun p : A × I => F k p.1 p.2)
      (fun p => hF k p.1 p.2)) (G z) x = _
    change _ = v44Projection (v44L2Columns μ (fun p : A × I => F k p.1 p.2)
      (fun p => hF k p.1 p.2)) (G w) x
    rw [hz,hw,hh (label x) ⟨x,hx,rfl⟩]

/-- Translate the concrete stage product to the product used by the
fixed-grid variation theorem. -/
theorem v23838_stage_time_product (μ : Measure Ω)
    (F : V50ColumnFamily (Ω := Ω) (H := H) (Atom := A) (Label := I))
    (hF : ∀ t k a i, MemLp (F t k a i) 2 μ) (t m : ℕ) (z : Lp H 2 μ) :
    v23835TimeProduct (fun k s => v50AnchorStageSpan μ F hF s k) t m z =
      v1101LocalProduct (v50AnchorStageColumns μ F hF t) z m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change (v50AnchorStageSpan μ F hF t k).starProjection
      (v23835TimeProduct (fun k s => v50AnchorStageSpan μ F hF s k) t k z) = _
    rw [ih] <;> rfl

/-- The later partition inherits saturation of every earlier r-cell union. -/
theorem v23838_refined_saturation (label : ℕ → Ω → A)
    (href : ∀ r t, r ≤ t → ∀ x y, label t x = label t y → label r x = label r y)
    (r t : ℕ) (hrt : r ≤ t) (S : Set Ω)
    (hsat : ∀ x ∈ S, ∀ y, label r y = label r x → y ∈ S) :
    ∀ x ∈ S, ∀ y, label t y = label t x → y ∈ S := by
  intro x hx y hy
  exact hsat x hx y (href r t hrt y x hy)

/-- Local output at a selected r-cell union is unchanged when the input
is replaced by its restriction to the common union of all selected r-cells.
The actual projection family and its support hypotheses are explicit. -/
theorem v23838_common_jump_local (μ : Measure Ω)
    (F : V50ColumnFamily (Ω := Ω) (H := H) (Atom := A) (Label := I))
    (hF : ∀ t k a i, MemLp (F t k a i) 2 μ)
    (label : ℕ → Ω → A)
    (hs : ∀ t k a i x, label t x ≠ a → F t k a i x = 0)
    (href : ∀ r t, r ≤ t → ∀ x y, label t x = label t y → label r x = label r y)
    (r t m : ℕ) (hrt : r ≤ t) (U S : Set Ω) (hU : MeasurableSet U)
    (hS : MeasurableSet S) (hsub : U ⊆ S)
    (hsat : ∀ x ∈ U, ∀ y, label r y = label r x → y ∈ U) (z : Lp H 2 μ) :
    let T := fun s => v23835TimeProduct (fun k t => v50AnchorStageSpan μ F hF t k) s m
    let X := v23RestrictL2 μ S hS z
    v23RestrictL2 μ U hU (T t X-T r X) = v23RestrictL2 μ U hU (T t z-T r z) := by
  dsimp only
  let X := v23RestrictL2 μ S hS z
  let T := fun s => v23835TimeProduct (fun k t => v50AnchorStageSpan μ F hF t k) s m
  have he : ∀ᵐ x ∂μ, x ∈ U → X x = z x := by
    filter_upwards [v23_restrict_ae μ S hS z] with x hx hu
    exact hx.trans (Set.indicator_of_mem (hsub hu) _)
  have hloc (s : ℕ) (h : ∀ x ∈ U, ∀ y, label s y = label s x → y ∈ U) :
      ∀ᵐ x ∂μ, x ∈ U → T s X x = T s z x := by
    simpa only [T,v23838_stage_time_product,v50AnchorStageColumns] using
      v23838_stage_local μ (label s) (F s) (hF s) (hs s) U h X z he m
  apply v23838_restrict_congr
  filter_upwards [hloc r hsat, hloc t (v23838_refined_saturation label r t hrt U hsat),
    Lp.coeFn_sub (T t X) (T r X), Lp.coeFn_sub (T t z) (T r z)] with x hr ht h₁ h₂ hx
  rw [h₁,h₂,hr hx,ht hx]

/-- One fixed inner block, one fixed outer grid: all selected jumps are
charged to ONE input, not the number of outer positions. The enlarged
endpoint region is the actual union of earlier atoms intersecting the uses. -/
theorem v23838_common_grid_energy {N : ℕ} (μ : Measure Ω)
    (F : V50ColumnFamily (Ω := Ω) (H := H) (Atom := A) (Label := I))
    (hF : ∀ t k a i, MemLp (F t k a i) 2 μ) (hinh : V50OneStepRefinement μ F)
    (label : ℕ → Ω → A) (hs : ∀ t k a i x, label t x ≠ a → F t k a i x = 0)
    (href : ∀ r t, r ≤ t → ∀ x y, label t x = label t y → label r x = label r y)
    (hm : ∀ s a, MeasurableSet {x | label s x = a})
    (f : Fin (N+1) → ℕ) (hf : Monotone f) (m v : ℕ)
    (J : Finset (Fin N)) (U : Fin N → Set Ω) (hU : ∀ j, MeasurableSet (U j))
    (hsat : ∀ j, ∀ x ∈ U j, ∀ y, label (f j.castSucc) y = label (f j.castSucc) x → y ∈ U j)
    (z : Lp H 2 μ) :
    let V := v23838EndpointHull (label v) (v23838CommonSupport J U)
    let hV := (v23838_endpoint_hull (label v) (hm v) (v23838CommonSupport J U)).1
    let T := fun s => v23835TimeProduct (fun k t => v50AnchorStageSpan μ F hF t k) s m
    (∑ j ∈ J, ‖v23RestrictL2 μ (U j) (hU j) (T (f j.succ) z-T (f j.castSucc) z)‖^2) ≤
      (m:ℝ)^2*(v20PaperL N)^(2*(m-1))*‖v23RestrictL2 μ V hV z‖^2 := by
  classical
  dsimp only
  let S := v23838CommonSupport J U
  let hS := v23838_common_measurable J U hU
  let V := v23838EndpointHull (label v) S
  let hV := (v23838_endpoint_hull (label v) (hm v) S).1
  let X := v23RestrictL2 μ S hS z
  let T := fun s => v23835TimeProduct (fun k t => v50AnchorStageSpan μ F hF t k) s m
  let C := (m:ℝ)^2*(v20PaperL N)^(2*(m-1))
  have he (j : Fin N) (hj : j ∈ J) :
      v23RestrictL2 μ (U j) (hU j) (T (f j.succ) z-T (f j.castSucc) z) =
      v23RestrictL2 μ (U j) (hU j) (T (f j.succ) X-T (f j.castSucc) X) := by
    exact (v23838_common_jump_local μ F hF label hs href (f j.castSucc) (f j.succ) m
      (hf (by simp [Fin.le_iff_val_le_val])) (U j) S (hU j) hS
      (v23838_common_contains J U j hj) (hsat j) z).symm
  have hgrid := v23835_product_grid_energy m (fun k t => v50AnchorStageSpan μ F hF t k)
    (fun k a b hab => v50_anchor_stage_span_mono μ F hF hinh k a b hab) f hf X
  calc
    _ ≤ ∑ j ∈ J, ‖T (f j.succ) X-T (f j.castSucc) X‖^2 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [he j hj]
      exact pow_le_pow_left₀ (norm_nonneg _) (v23838_restrict_contract μ (U j) (hU j) _) 2
    _ ≤ ∑ j : Fin N, ‖T (f j.succ) X-T (f j.castSucc) X‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun _ _ _ => sq_nonneg _)
    _ ≤ C*‖X‖^2 := hgrid
    _ ≤ C*‖v23RestrictL2 μ V hV z‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (by unfold C v20PaperL; positivity)
      exact v23838_restrict_energy_mono μ S V hS hV (v23838_endpoint_hull (label v) (hm v) S).2 z
/-- Sum over original inner blocks of a fixed length. The remaining
input budget is the endpoint variation of Lemma 7.3, not one budget per
outer position. The common input can be different for each inner block. -/
theorem v23838_inner_grid_sum {N : ℕ} {B : Type*} [Fintype B]
    (μ : Measure Ω)
    (F : V50ColumnFamily (Ω := Ω) (H := H) (Atom := A) (Label := I))
    (hF : ∀ t k a i, MemLp (F t k a i) 2 μ) (hinh : V50OneStepRefinement μ F)
    (label : ℕ → Ω → A) (hs : ∀ t k a i x, label t x ≠ a → F t k a i x = 0)
    (href : ∀ r t, r ≤ t → ∀ x y, label t x = label t y → label r x = label r y)
    (hm : ∀ s a, MeasurableSet {x | label s x = a})
    (f : Fin (N+1) → ℕ) (hf : Monotone f) (m : ℕ)
    (v : B → ℕ) (J : B → Finset (Fin N)) (U : B → Fin N → Set Ω)
    (hU : ∀ b j, MeasurableSet (U b j))
    (hsat : ∀ b j, ∀ x ∈ U b j, ∀ y,
      label (f j.castSucc) y = label (f j.castSucc) x → y ∈ U b j)
    (z : B → Lp H 2 μ) (E : ℝ)
    (hE : (∑ b, ‖v23RestrictL2 μ
      (v23838EndpointHull (label (v b)) (v23838CommonSupport (J b) (U b)))
      (v23838_endpoint_hull (label (v b)) (hm (v b))
        (v23838CommonSupport (J b) (U b))).1 (z b)‖^2) ≤ E) :
    let T := fun s => v23835TimeProduct (fun k t => v50AnchorStageSpan μ F hF t k) s m
    (∑ b, ∑ j ∈ J b, ‖v23RestrictL2 μ (U b j) (hU b j)
      (T (f j.succ) (z b)-T (f j.castSucc) (z b))‖^2) ≤
        (m:ℝ)^2*(v20PaperL N)^(2*(m-1))*E := by
  classical
  dsimp only
  let C := (m:ℝ)^2*(v20PaperL N)^(2*(m-1))
  let a := fun b => ‖v23RestrictL2 μ
    (v23838EndpointHull (label (v b)) (v23838CommonSupport (J b) (U b)))
    (v23838_endpoint_hull (label (v b)) (hm (v b))
      (v23838CommonSupport (J b) (U b))).1 (z b)‖^2
  calc
    _ ≤ ∑ b, C*a b := by
      apply Finset.sum_le_sum
      intro b _
      exact v23838_common_grid_energy μ F hF hinh label hs href hm f hf m (v b)
        (J b) (U b) (hU b) (hsat b) (z b)
    _ = C*(∑ b, a b) := by rw [Finset.mul_sum]
    _ ≤ C*E := mul_le_mul_of_nonneg_left hE (by unfold C v20PaperL; positivity)

end Locality
end OpenAI086

#print axioms OpenAI086.v23838_restrict_energy_mono
#print axioms OpenAI086.v23838_restrict_contract
#print axioms OpenAI086.v23838_restrict_congr
#print axioms OpenAI086.v23838_common_measurable
#print axioms OpenAI086.v23838_common_contains
#print axioms OpenAI086.v23838_common_subset
#print axioms OpenAI086.v23838_endpoint_hull
#print axioms OpenAI086.v23838_stage_local
#print axioms OpenAI086.v23838_stage_time_product
#print axioms OpenAI086.v23838_refined_saturation
#print axioms OpenAI086.v23838_common_jump_local
#print axioms OpenAI086.v23838_common_grid_energy

#print axioms OpenAI086.v23838_inner_grid_sum
