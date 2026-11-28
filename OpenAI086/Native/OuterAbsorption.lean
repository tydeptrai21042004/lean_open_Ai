import OpenAI086.Native.OuterRecursion

/-! The remaining finite-collection and absorption steps of Lemma 2.4
(p. 5). This module targets Proposition 2.3 => Theorem 2.2, not the
subsequent Gevrey/principal-value reconstruction of Theorem 1.1. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- A chosen actual dyadic ancestor; the default is never used when
forming the ancestor closure below. -/
def outerAncestorAt (L : V41Lattice) (I : V41Cell) (d : ℤ) : V41Cell :=
  if h : d ≤ I.1 then Classical.choose (cell_ancestor_exists L I d h) else I

theorem outer_ancestor_spec (L : V41Lattice) (I : V41Cell) (d : ℤ) (hd : d ≤ I.1) :
    (outerAncestorAt L I d).1 = d ∧ v41Interval L I ⊆ v41Interval L (outerAncestorAt L I d) := by
  unfold outerAncestorAt
  rw [dif_pos hd]
  exact Classical.choose_spec (cell_ancestor_exists L I d hd)

def outerAncestors (L : V41Lattice) (I R : V41Cell) : Finset V41Cell :=
  (Finset.Icc R.1 I.1).image (outerAncestorAt L I)

theorem outer_ancestors_mem (L : V41Lattice) (I R J : V41Cell) :
    J ∈ outerAncestors L I R ↔ R.1 ≤ J.1 ∧ v41Interval L I ⊆ v41Interval L J := by
  classical
  constructor
  · intro h
    obtain ⟨d,hd,hJ⟩ := Finset.mem_image.mp h
    have hs := outer_ancestor_spec L I d (Finset.mem_Icc.mp hd).2
    rw [← hJ]
    exact ⟨by rw [hs.1]; exact (Finset.mem_Icc.mp hd).1, hs.2⟩
  · rintro ⟨hd,hs⟩
    have hJI := depth_le_of_cell_subset L I J hs
    have ha := outer_ancestor_spec L I J.1 hJI
    obtain ⟨x,hx⟩ := cell_nonempty L I
    have hsub := cell_subset_of_overlap L (outerAncestorAt L I J.1) J (by rw [ha.1]) ⟨x,ha.2 hx,hs hx⟩
    exact Finset.mem_image.mpr ⟨J.1,Finset.mem_Icc.mpr ⟨hd,hJI⟩,
      cell_eq_of_subset_same_depth L _ J ha.1 hsub⟩

/-- Add every missing intermediate ancestor, but no extra summation
cells. Including R permits the case of an empty summation subset. -/
def outerTree (L : V41Lattice) (S : Finset V41Cell) (R : V41Cell) : Finset V41Cell :=
  (insert R S).biUnion (fun I => outerAncestors L I R)

theorem outer_tree_rooted (L : V41Lattice) (S : Finset V41Cell) (R : V41Cell)
    (hs : ∀ I ∈ S, v41Interval L I ⊆ v41Interval L R) : V41RootedTree L (outerTree L S R) R := by
  classical
  have hsub (I : V41Cell) (hi : I ∈ insert R S) : v41Interval L I ⊆ v41Interval L R := by
    rcases Finset.mem_insert.mp hi with h | h
    · subst I; exact Set.Subset.rfl
    · exact hs I h
  refine ⟨Finset.mem_biUnion.mpr ⟨R,Finset.mem_insert_self _ _, (outer_ancestors_mem L R R R).mpr ⟨le_rfl,Set.Subset.rfl⟩⟩, ?_, ?_⟩
  · intro J hj
    obtain ⟨I,hi,hIJ⟩ := Finset.mem_biUnion.mp hj
    have h := (outer_ancestors_mem L I R J).mp hIJ
    obtain ⟨x,hx⟩ := cell_nonempty L I
    exact cell_subset_of_overlap L J R h.1 ⟨x,h.2 hx,hsub I hi hx⟩
  · intro J hj K hJK hKR
    obtain ⟨I,hi,hIJ⟩ := Finset.mem_biUnion.mp hj
    have h := (outer_ancestors_mem L I R J).mp hIJ
    exact Finset.mem_biUnion.mpr ⟨I,hi,(outer_ancestors_mem L I R K).mpr
      ⟨depth_le_of_cell_subset L K R hKR,h.2.trans hJK⟩⟩

theorem outer_tree_contains (L : V41Lattice) (S : Finset V41Cell) (R : V41Cell)
    (hs : ∀ I ∈ S, v41Interval L I ⊆ v41Interval L R) : S ⊆ outerTree L S R := by
  classical
  intro I hi
  exact Finset.mem_biUnion.mpr ⟨I,Finset.mem_insert_of_mem hi,(outer_ancestors_mem L I R I).mpr
    ⟨depth_le_of_cell_subset L I R (hs I hi),Set.Subset.rfl⟩⟩

/-- Constant 16^(4/q) times 4/3 in the original outer reduction. -/
def outerConstant (q : ℝ) : ℝ≥0∞ := ((16 : ℝ≥0∞)^q⁻¹)^4 * (4/3)

theorem outer_constant_finite (q : ℝ) (hq : 0 < q) : outerConstant q < ⊤ := by
  unfold outerConstant
  apply ENNReal.mul_lt_top _ (by norm_num)
  have hf : (16 : ℝ≥0∞)^q⁻¹ < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hq)).2 (by norm_num)
  first
  | exact ENNReal.pow_lt_top hf
  | exact ENNReal.pow_lt_top hf.ne
  | simpa [pow_succ] using ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hf hf) hf) hf

/-- Extend the rooted estimate to any finite collection, using its
maximal cells as disjoint roots. This is equivalent to the paper's
common top depth after filling the unused ancestors. The summation
cells and their original N-depth range are unchanged. -/
theorem outer_collection_bound (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q)
    (c A : ℝ≥0∞) (N : ℕ) (hA : A < ⊤) (hcf : c < ⊤)
    (hp : OuterNormalizedAt c0 C0 q c A N)
    (L : V41Lattice) (S : Finset V41Cell) (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hd : V41DepthRange S N) (hw : ∀ I ∈ S, V41Admissible L I c0 C0 (w I))
    (hf : V41CompactInputs q f) :
    v41LocalSum L S w f ≤ (outerConstant q * (A+c*v41CN c0 C0 q N)) * v41MaximalIntegral q f := by
  classical
  let B := firstBadCells L S
  have hdis : Set.PairwiseDisjoint (B : Set V41Cell) (v41Interval L) := first_bad_disjoint L S
  have hkeep : outerRetained L S B = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro I hi
    have h := Finset.mem_filter.mp hi
    exact h.2 (first_bad_covers L S I h.1)
  have hsplit := outer_sum_split L S B hdis (fun I => outerLength L I * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) f‖)
  change v41LocalSum L S w f = v41LocalSum L (outerRetained L S B) w f + ∑ J ∈ B, v41LocalSum L (outerSubtree L S J) w f at hsplit
  rw [hkeep] at hsplit
  simp [v41LocalSum] at hsplit
  let K := outerConstant q * (A+c*v41CN c0 C0 q N)
  have hr (J : V41Cell) (hj : J ∈ B) : v41LocalSum L (outerSubtree L S J) w f ≤
      K * ∫⁻ x in v41Interval L J, ∏ j, v41Mq q (f j) x := by
    let U := outerSubtree L S J
    have hu : ∀ I ∈ U, v41Interval L I ⊆ v41Interval L J := fun I hi => (Finset.mem_filter.mp hi).2
    have hdu : V41DepthRange U N := by
      obtain ⟨d,hh⟩ := hd
      exact ⟨d,fun I hi => hh I (Finset.mem_filter.mp hi).1⟩
    have h := outer_root_bound L (outerTree L U J) U J c0 C0 q hc hq c A N hA hcf hp w f
      (outer_tree_rooted L U J hu) (outer_tree_contains L U J hu) hdu
      (fun I hi => hw I (Finset.mem_filter.mp hi).1) hf
    simpa only [K, outerConstant, mul_right_comm] using h
  change v41LocalSum L S w f ≤ K * v41MaximalIntegral q f
  calc
    _ = ∑ J ∈ B, v41LocalSum L (outerSubtree L S J) w f := by simpa [v41LocalSum] using hsplit
    _ ≤ ∑ J ∈ B, K * ∫⁻ x in v41Interval L J, ∏ j, v41Mq q (f j) x := Finset.sum_le_sum hr
    _ = K * ∫⁻ x in ⋃ J ∈ B, v41Interval L J, ∏ j, v41Mq q (f j) x := by
      rw [Finset.mul_sum, lintegral_biUnion_finset hdis (fun _ _ => measurableSet_Ico)]
    _ ≤ _ := mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

theorem outer_CN_self_bound (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q)
    (c A : ℝ≥0∞) (N : ℕ) (hA : A < ⊤) (hcf : c < ⊤)
    (hp : OuterNormalizedAt c0 C0 q c A N) :
    v41CN c0 C0 q N ≤ outerConstant q * (A+c*v41CN c0 C0 q N) := by
  apply CN_le_of_bound
  intro L S w f hd hw hf
  exact outer_collection_bound c0 C0 q hc hq c A N hA hcf hp L S w f hd hw hf

/-- The actual infimum C_N is finite by the continuous local estimate.
Consequently absorption takes place in R rather than cancelling an
infinite extended-real quantity. -/
theorem outer_CN_absorb (c0 C0 q c : ℝ) (hc : 0 < c0) (hq : 2 ≤ q)
    (hc0 : 0 ≤ c) (A : ℝ≥0∞) (hA : A < ⊤) (N : ℕ)
    (hsmall : (outerConstant q).toReal*c ≤ 1/2)
    (hp : OuterNormalizedAt c0 C0 q (ENNReal.ofReal c) A N) :
    v41CN c0 C0 q N ≤ ENNReal.ofReal (2*(outerConstant q).toReal*A.toReal) := by
  let X := v41CN c0 C0 q N
  let K := outerConstant q
  have hX : X < ⊤ := CN_finite_native c0 C0 q hc hq N
  have hK : K < ⊤ := outer_constant_finite q (by linarith)
  have h := outer_CN_self_bound c0 C0 q hc hq (ENNReal.ofReal c) A N hA ENNReal.ofReal_lt_top hp
  have hf : K * (A+ENNReal.ofReal c*X) ≠ ⊤ :=
    (ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr ⟨hA, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX⟩)).ne
  have hr := ENNReal.toReal_mono hf h
  change X.toReal ≤ (K*(A+ENNReal.ofReal c*X)).toReal at hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hA.ne (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX).ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at hr
  have hs : K.toReal*c ≤ 1/2 := hsmall
  have hreal : X.toReal ≤ 2*K.toReal*A.toReal := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (ENNReal.toReal_nonneg : 0 ≤ X.toReal)]
  have hb := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal hX.ne] at hb
  exact hb

/-- First implication of Lemma 2.4 with the original existential
quantifiers: no independent local uniform bound is assumed. -/
theorem outer_uniform_of_normalized (c0 C0 : ℝ) (hc : 0 < c0)
    (hp : V41NormalizedAbsorptionGoal c0 C0) : V41UniformLocalGoal c0 C0 := by
  obtain ⟨q,hq,hq3,cmax,hcm,hp⟩ := hp
  let K := (outerConstant q).toReal
  let c := min (cmax/2) (1/(2*(K+1)))
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hcpos : 0 < c := by dsimp [c]; exact lt_min (by positivity) (by positivity)
  have hcmax : c < cmax := (min_le_left _ _).trans_lt (by linarith)
  have hcsmall : K*c ≤ 1/2 := by
    have h := min_le_right (cmax/2) (1/(2*(K+1)))
    change c ≤ 1/(2*(K+1)) at h
    have hh := (le_div_iff₀ (show 0 < 2*(K+1) by positivity)).mp h
    nlinarith
  obtain ⟨A,hA,hp⟩ := hp c hcpos hcmax
  refine ⟨q,hq,hq3,ENNReal.ofReal (2*K*A.toReal),ENNReal.ofReal_lt_top,?_⟩
  intro N
  exact outer_CN_absorb c0 C0 q c hc hq.le hcpos.le A hA N hcsmall (hp N)

end OpenAI086.Native
