import OpenAI086.Native.OuterNormalization

/-! Actual first-stop subtrees and recursive summation in Lemma 2.4.
Induction on the number of available dyadic cells implements the paper's
restarts. Good sets are charged inside the current root so the same
integral is never charged twice. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

theorem scale_lt_of_depth_lt (L : V41Lattice) {d e : ℤ} (h : d < e) : L.scale e < L.scale d := by
  have hs (n : ℤ) : L.scale (n+1) < L.scale n := by
    rw [L.half_scale]; linarith [L.scale_pos n]
  have ha : ∀ k : ℕ, L.scale (d + (k : ℤ)) ≤ L.scale d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hs (d+(k:ℤ))
      push_cast
      rw [← add_assoc]
      exact hh.le.trans ih
  let k := (e-d-1).toNat
  have he : e = d + (k : ℤ) + 1 := by dsimp [k]; omega
  rw [he]
  exact (hs _).trans_le (ha k)

theorem depth_le_of_cell_subset (L : V41Lattice) (I J : V41Cell)
    (h : v41Interval L I ⊆ v41Interval L J) : J.1 ≤ I.1 := by
  by_contra hn
  have ht := scale_lt_of_depth_lt L (lt_of_not_ge hn)
  have hm := measure_mono (μ := (volume : Measure ℝ)) h
  rw [cell_volume, cell_volume] at hm
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (L.scale_pos I.1).le, ENNReal.toReal_ofReal (L.scale_pos J.1).le] at hr
  exact (not_lt_of_ge hr) ht

theorem cell_nonempty (L : V41Lattice) (I : V41Cell) : (v41Interval L I).Nonempty :=
  ⟨v41Left L I, le_rfl, lt_add_of_pos_right _ (L.scale_pos I.1)⟩

theorem cell_eq_of_subset_same_depth (L : V41Lattice) (I J : V41Cell)
    (hd : I.1 = J.1) (hs : v41Interval L I ⊆ v41Interval L J) : I = J := by
  by_contra hn
  obtain ⟨x,hx⟩ := cell_nonempty L I
  exact (Set.disjoint_left.mp (cell_disjoint L I J hd hn)) hx (hs hx)

/-- Descendant subtree with the stopped cell as its root. -/
def outerSubtree (L : V41Lattice) (T : Finset V41Cell) (J : V41Cell) : Finset V41Cell := by
  classical
  exact T.filter (fun I => v41Interval L I ⊆ v41Interval L J)

/-- Retain precisely the cells not contained in any first stop. -/
def outerRetained (L : V41Lattice) (T B : Finset V41Cell) : Finset V41Cell := by
  classical
  exact T.filter (fun I => ¬ ∃ J ∈ B, v41Interval L I ⊆ v41Interval L J)

theorem outer_subtree_rooted (L : V41Lattice) (T : Finset V41Cell) (R J : V41Cell)
    (hT : V41RootedTree L T R) (hJ : J ∈ T) : V41RootedTree L (outerSubtree L T J) J := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨hJ, Set.Subset.rfl⟩, ?_, ?_⟩
  · intro I hI
    exact (Finset.mem_filter.mp hI).2
  · intro I hI K hIK hKJ
    exact Finset.mem_filter.mpr ⟨hT.2.2 I (Finset.mem_filter.mp hI).1 K hIK
      (hKJ.trans (hT.2.1 J hJ)), hKJ⟩

theorem outer_retained_rooted (L : V41Lattice) (T B : Finset V41Cell) (R : V41Cell)
    (hT : V41RootedTree L T R)
    (hB : ∀ J ∈ B, R.1 < J.1) : V41RootedTree L (outerRetained L T B) R := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨hT.1, ?_⟩, ?_, ?_⟩
  · rintro ⟨J,hJ,hs⟩
    exact (not_lt_of_ge (depth_le_of_cell_subset L R J hs)) (hB J hJ)
  · intro I hI
    exact hT.2.1 I (Finset.mem_filter.mp hI).1
  · intro I hI K hIK hKR
    have hi := Finset.mem_filter.mp hI
    refine Finset.mem_filter.mpr ⟨hT.2.2 I hi.1 K hIK hKR, ?_⟩
    rintro ⟨J,hJ,hKJ⟩
    exact hi.2 ⟨J,hJ,hIK.trans hKJ⟩

theorem outer_stop_member (L : V41Lattice) (T : Finset V41Cell) (R : V41Cell)
    (g : Fin 4 → ℝ → ℝ≥0∞) (m : Fin 4 → ℝ≥0∞) (J : V41Cell)
    (hJ : J ∈ outerFirstStops L R T g m) :
    J ∈ T ∧ R.1 < J.1 ∧ v41Interval L J ⊆ v41Interval L R := by
  classical
  have hj := (first_bad_mem L _ J).mp hJ
  obtain ⟨j,_,hh⟩ := Finset.mem_biUnion.mp hj.1
  exact ⟨(Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2.1,
    (Finset.mem_filter.mp hh).2.2.1⟩

theorem outer_subtree_card_lt (L : V41Lattice) (T : Finset V41Cell) (R J : V41Cell)
    (hR : R ∈ T) (hd : R.1 < J.1) : (outerSubtree L T J).card < T.card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro he
  have hr : R ∈ outerSubtree L T J := he.symm ▸ hR
  exact (not_lt_of_ge (depth_le_of_cell_subset L R J (Finset.mem_filter.mp hr).2)) hd

/-- Exact disjoint decomposition of the actual original summation cells,
not an inequality that overcounts intersecting branches. -/
theorem outer_sum_split (L : V41Lattice) (S B : Finset V41Cell)
    (hB : Set.PairwiseDisjoint (B : Set V41Cell) (v41Interval L)) (a : V41Cell → ℝ≥0∞) :
    (∑ I ∈ S, a I) = (∑ I ∈ outerRetained L S B, a I) +
      ∑ J ∈ B, ∑ I ∈ outerSubtree L S J, a I := by
  classical
  let F := fun J => outerSubtree L S J
  have hdis : (B : Set V41Cell).PairwiseDisjoint F := by
    intro J hJ K hK hne
    apply Finset.disjoint_left.mpr
    intro I hi hk
    obtain ⟨x,hx⟩ := cell_nonempty L I
    exact (Set.disjoint_left.mp (hB hJ hK hne)) ((Finset.mem_filter.mp hi).2 hx)
      ((Finset.mem_filter.mp hk).2 hx)
  have hu : B.biUnion F ⊆ S := by
    intro I hi
    obtain ⟨J,_,hI⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp hI).1
  have he : outerRetained L S B = S \ B.biUnion F := by
    ext I
    simp [outerRetained, F, outerSubtree, and_assoc]
  rw [he, ← Finset.sum_biUnion hdis]
  exact (Finset.sum_sdiff hu).symm

/-- One-root sparse charge, in the actual good set (not the whole line).
This permits recursion on disjoint stopped subtrees. -/
theorem outer_charge_one_good (L : V41Lattice) (R : V41Cell) (B : Finset V41Cell)
    (q : ℝ) (hq : 0 < q) (f : Fin 4 → ℝ → ℂ) (hf : V41CompactInputs q f)
    (hB : ∀ J ∈ B, v41Interval L J ⊆ v41Interval L R)
    (hdis : Set.PairwiseDisjoint (B : Set V41Cell) (v41Interval L))
    (hpack : (∑ J ∈ B, outerLength L J) ≤ outerLength L R / 4) :
    outerLength L R * ∏ j, v41LocalNorm L R (ENNReal.ofReal q) (f j) ≤
      (4/3 : ℝ≥0∞) * ∫⁻ x in outerGoodSet L R B, ∏ j, v41Mq q (f j) x := by
  let a := ∏ j, v41LocalNorm L R (ENNReal.ofReal q) (f j)
  have hs := outer_good_volume L R B hdis hB hpack
  have h : (3/4 : ℝ≥0∞) * outerLength L R * a ≤
      ∫⁻ x in outerGoodSet L R B, ∏ j, v41Mq q (f j) x := by
    calc
      _ ≤ volume (outerGoodSet L R B)*a := mul_le_mul_right hs a
      _ = ∫⁻ _x in outerGoodSet L R B, a := by rw [setLIntegral_const, mul_comm]
      _ ≤ _ := by
        apply setLIntegral_mono' (outer_good_measurable L R B)
        intro x hx
        exact Finset.prod_le_prod fun j _ => local_norm_le_Mq L R hq hx.1 (f j) (hf j).2
  have hc : (4/3 : ℝ≥0∞)*(3/4) = 1 := by norm_num
  calc
    _ = (4/3 : ℝ≥0∞)*((3/4 : ℝ≥0∞)*outerLength L R*a) := by
      rw [← mul_assoc, ← mul_assoc, hc, one_mul]
    _ ≤ _ := _root_.mul_le_mul_right h _

/-- The root integral is partitioned into its good set and the stopped
intervals. This is the measure counterpart of outer_sum_split. -/
theorem outer_integral_split (L : V41Lattice) (R : V41Cell) (B : Finset V41Cell)
    (hB : ∀ J ∈ B, v41Interval L J ⊆ v41Interval L R)
    (hdis : Set.PairwiseDisjoint (B : Set V41Cell) (v41Interval L)) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in v41Interval L R, g x) = (∫⁻ x in outerGoodSet L R B, g x) +
      ∑ J ∈ B, ∫⁻ x in v41Interval L J, g x := by
  have hu : stoppedUnion L B ⊆ v41Interval L R := Set.iUnion₂_subset hB
  have he : outerGoodSet L R B ∪ stoppedUnion L B = v41Interval L R := Set.diff_union_of_subset hu
  have hd : Disjoint (outerGoodSet L R B) (stoppedUnion L B) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 hy
  have hsplit : (∫⁻ x in outerGoodSet L R B ∪ stoppedUnion L B, g x) =
      (∫⁻ x in outerGoodSet L R B, g x) + ∫⁻ x in stoppedUnion L B, g x := by
    first
    | exact lintegral_union (stopped_union_measurable L B) hd
    | exact lintegral_union hd (stopped_union_measurable L B)
    | exact?
  rw [← he, hsplit]
  congr 1
  unfold stoppedUnion
  exact lintegral_biUnion_finset hdis (fun _ _ => measurableSet_Ico)

/-- Complete recursive root estimate conditional on precisely Proposition
2.3, with the fixed q,c,A. No additional normalized-segment or packing
estimate is an input. The good-set charging is local to each root. -/
theorem outer_root_bound (L : V41Lattice) (T S : Finset V41Cell) (R : V41Cell)
    (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q) (c A : ℝ≥0∞) (N : ℕ)
    (hA : A < ⊤) (hcfin : c < ⊤) (hp : OuterNormalizedAt c0 C0 q c A N)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hT : V41RootedTree L T R) (hS : S ⊆ T) (hd : V41DepthRange S N)
    (hw : ∀ I ∈ S, V41Admissible L I c0 C0 (w I)) (hf : V41CompactInputs q f) :
    v41LocalSum L S w f ≤
      (((16 : ℝ≥0∞)^q⁻¹)^4 * (A + c * v41CN c0 C0 q N) * (4/3)) *
        ∫⁻ x in v41Interval L R, ∏ j, v41Mq q (f j) x := by
  classical
  let K := ((16 : ℝ≥0∞)^q⁻¹)^4 * (A + c * v41CN c0 C0 q N)
  let g := fun j : Fin 4 => outerDensity q (f j)
  let m := fun (R : V41Cell) (j : Fin 4) => outerAverage L R q (f j)
  have hmain : ∀ n : ℕ, ∀ (T S : Finset V41Cell) (R : V41Cell), T.card = n →
      V41RootedTree L T R → S ⊆ T → V41DepthRange S N →
      (∀ I ∈ S, V41Admissible L I c0 C0 (w I)) →
      v41LocalSum L S w f ≤ (K * (4/3)) * ∫⁻ x in v41Interval L R, ∏ j, v41Mq q (f j) x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T S R hn hT hS hd hw
      by_cases hz : ∀ j, m R j ≠ 0
      swap
      · push_neg at hz
        obtain ⟨j,hj⟩ := hz
        rw [outer_zero_root_sum L R S c0 C0 q hc hq w f hw hf (fun I hI => hT.2.1 I (hS hI)) j hj]
        exact zero_le _
      let B := outerFirstStops L R T g (m R)
      have hB (J : V41Cell) (hJ : J ∈ B) := outer_stop_member L T R g (m R) J hJ
      have hdis : Set.PairwiseDisjoint (B : Set V41Cell) (v41Interval L) := first_bad_disjoint L _
      have hpack := outer_first_stop_packing L R T g (m R) hz
        (fun j => outer_average_finite L R q (by linarith) _ (hf j).2)
        (fun j => outer_average_mass L R q (f j))
      have hTr := outer_retained_rooted L T B R hT (fun J hJ => (hB J hJ).2.1)
      let Sr := outerRetained L S B
      have hSr : Sr ⊆ outerRetained L T B := by
        intro I hi
        exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      have hdsub (U : Finset V41Cell) (hu : U ⊆ S) : V41DepthRange U N := by
        obtain ⟨d,hh⟩ := hd
        exact ⟨d,fun I hi => hh I (hu hi)⟩
      have hkeep : ∀ I ∈ outerRetained L T B, ∀ j,
          v41LocalNorm L I (ENNReal.ofReal q) (f j) ≤ outerDivisor L R q (f j) := by
        intro I hi j
        have hI := Finset.mem_filter.mp hi
        have hsub := hT.2.1 I hI.1
        have hdepth := depth_le_of_cell_subset L I R hsub
        apply outer_norm_of_mass_le L R I q (by linarith) _ (hf j).2
        by_cases he : R.1 = I.1
        · have hIR := cell_eq_of_subset_same_depth L I R he.symm hsub
          subst I
          rw [outer_average_mass L R q (f j)]
          exact mul_le_mul_right (by simpa using mul_le_mul_right (show (1 : ℝ≥0∞) ≤ 16 by norm_num) (m R j)) _
        · exact outer_retained_mass L R I T g (m R) hI.1 (lt_of_le_of_ne hdepth he) hsub hI.2 j
      have hs := outer_normalized_segment L (outerRetained L T B) Sr R c0 C0 q (by linarith) c A N hp w f
        hTr hSr (hdsub Sr (Finset.filter_subset _ _))
        (fun I hi => hw I (Finset.mem_filter.mp hi).1) hf hz hkeep
      have hcharge := outer_charge_one_good L R B q (by linarith) f hf (fun J hJ => (hB J hJ).2.2) hdis hpack
      have hret : v41LocalSum L Sr w f ≤ (K*(4/3)) * ∫⁻ x in outerGoodSet L R B, ∏ j, v41Mq q (f j) x := by
        exact hs.trans (by rw [mul_assoc]; exact _root_.mul_le_mul_right hcharge K)
      have hchild (J : V41Cell) (hJ : J ∈ B) :
          v41LocalSum L (outerSubtree L S J) w f ≤ (K*(4/3)) * ∫⁻ x in v41Interval L J, ∏ j, v41Mq q (f j) x := by
        have hj := hB J hJ
        have hlt := outer_subtree_card_lt L T R J hT.1 hj.2.1
        rw [hn] at hlt
        apply ih _ hlt (outerSubtree L T J) (outerSubtree L S J) J rfl
          (outer_subtree_rooted L T R J hT hj.1)
        · intro I hi
          exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
        · exact hdsub _ (Finset.filter_subset _ _)
        · exact fun I hi => hw I (Finset.mem_filter.mp hi).1
      have hsplit := outer_sum_split L S B hdis (fun I => outerLength L I * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) f‖)
      change v41LocalSum L S w f = v41LocalSum L Sr w f + ∑ J ∈ B, v41LocalSum L (outerSubtree L S J) w f at hsplit
      rw [hsplit, outer_integral_split L R B (fun J hJ => (hB J hJ).2.2) hdis, mul_add, Finset.mul_sum]
      exact add_le_add hret (Finset.sum_le_sum hchild)
  exact hmain T.card T S R rfl hT hS hd hw

end OpenAI086.Native
