import OpenAI086.Section07_08_Sides.HullSparseCharging
import OpenAI086.Native.OuterGeometry

/-! Section 7.6, p.61. Actual finite laminar measured cells. The cut is
computed from the original fixed scores, never from a truncated stack.
The joint cap is valid on the whole root, including removed branches.
Uncompiled proof candidates. -/
noncomputable section
namespace OpenAI086
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {Ω Cell G : Type*}

/-- A first crossing has no strictly earlier bad ancestor. -/
def V23833First (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) (i : Cell) : Prop :=
  bad i ∧ ∀ j, d j < d i → J i ⊆ J j → ¬ bad j

/-- Retention excludes the triggering cell as well as every descendant. -/
def V23833Retained (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) (i : Cell) : Prop :=
  ∀ j, d j ≤ d i → J i ⊆ J j → ¬ bad j

/-- Every bad cell has a first bad ancestor, possibly itself. -/
theorem v23833_first_exists (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) (i : Cell) (hi : bad i) :
    ∃ j, V23833First J d bad j ∧ d j ≤ d i ∧ J i ⊆ J j := by
  classical
  have aux : ∀ n : ℕ, ∀ i : Cell, d i = n → bad i →
      ∃ j, V23833First J d bad j ∧ d j ≤ d i ∧ J i ⊆ J j := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hn hb
      by_cases h : V23833First J d bad i
      · exact ⟨i, h, le_rfl, Set.Subset.rfl⟩
      · have hex : ∃ j, d j < d i ∧ J i ⊆ J j ∧ bad j := by
          by_contra hh
          apply h
          refine ⟨hb, ?_⟩
          intro j hj hs hbad
          exact hh ⟨j, hj, hs, hbad⟩
        obtain ⟨j,hj,hs,hb'⟩ := hex
        obtain ⟨k,hk,hkj,hsub⟩ := ih (d j) (by omega) j rfl hb'
        exact ⟨k,hk,le_trans hkj hj.le,hs.trans hsub⟩
  exact aux (d i) i rfl hi

/-- Distinct intersecting cells must be strictly ordered by ancestry.
In a half-open dyadic tree this is its usual laminarity property. -/
theorem v23833_first_disjoint (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop)
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (i j : Cell) (hne : i ≠ j)
    (hi : V23833First J d bad i) (hj : V23833First J d bad j) :
    Disjoint (J i) (J j) := by
  by_contra h
  rcases hlam i j hne h with h' | h'
  · exact hj.2 i h'.1 h'.2 hi.1
  · exact hi.2 j h'.1 h'.2 hj.1

/-- Removed cells are exactly those below a first crossing. -/
theorem v23833_removed_iff (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) (i : Cell) :
    ¬ V23833Retained J d bad i ↔
      ∃ j, V23833First J d bad j ∧ d j ≤ d i ∧ J i ⊆ J j := by
  classical
  constructor
  · intro h
    have hex : ∃ j, d j ≤ d i ∧ J i ⊆ J j ∧ bad j := by
      by_contra hh
      apply h
      intro j hd hs hb
      exact hh ⟨j,hd,hs,hb⟩
    obtain ⟨j,hd,hs,hb⟩ := hex
    obtain ⟨k,hk,hkd,hks⟩ := v23833_first_exists J d bad j hb
    exact ⟨k,hk,hkd.trans hd,hs.trans hks⟩
  · rintro ⟨j,hj,hd,hs⟩ h
    exact h j hd hs hj.1

/-- The actual finite first-crossing family. -/
def v23833Cuts [Fintype Cell] (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) : Finset Cell := by
  classical
  exact Finset.univ.filter (V23833First J d bad)

theorem v23833_mem_cuts [Fintype Cell] (J : Cell → Set Ω) (d : Cell → ℕ)
    (bad : Cell → Prop) (i : Cell) :
    i ∈ v23833Cuts J d bad ↔ V23833First J d bad i := by
  classical
  simp [v23833Cuts]

/-- Original partial ancestor maximum. A non-hull cell does not enter S.
Zero is the maximum of an empty family. -/
def v23833Partial (S : Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : Cell → ℝ≥0) (i : Cell) : ℝ≥0 := by
  classical
  exact (S.filter (fun j => d j ≤ d i ∧ J i ⊆ J j)).sup a

/-- Pointwise retained maximum on the entire cells, not just on uses. -/
def v23833Max (S : Finset Cell) (J : Cell → Set Ω) (a : Cell → ℝ≥0)
    (x : Ω) : ℝ≥0 := by
  classical
  exact (S.filter (fun j => x ∈ J j)).sup a

/-- The original maximum is monotone as the path descends. -/
theorem v23833_partial_mono (S : Finset Cell) (J : Cell → Set Ω)
    (d : Cell → ℕ) (a : Cell → ℝ≥0) (i j : Cell)
    (hd : d i ≤ d j) (hs : J j ⊆ J i) :
    v23833Partial S J d a i ≤ v23833Partial S J d a j := by
  classical
  unfold v23833Partial
  apply Finset.sup_le
  intro k hk
  have h := Finset.mem_filter.mp hk
  exact Finset.le_sup (f := a) (Finset.mem_filter.mpr
    ⟨h.1,h.2.1.trans hd,hs.trans h.2.2⟩)

/-- A nonempty finite collection has a member of greatest depth. -/
theorem v23833_deepest (S : Finset Cell) (d : Cell → ℕ) (hS : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, d j ≤ d i := by
  classical
  let D := S.image d
  have hD : D.Nonempty := hS.image _
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Finset.max'_mem D hD)
  refine ⟨i, hi, ?_⟩
  intro j hj
  have hh := Finset.le_max' D (d j) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  simpa only [← he] using hh

/-- One common cut: individual and joint partial maxima. -/
def V23833Bad [Fintype G] (S : G → Finset Cell) (J : Cell → Set Ω)
    (d : Cell → ℕ) (a : G → Cell → ℝ≥0) (T U : ℝ≥0) (i : Cell) : Prop :=
  (∃ g, T < v23833Partial (S g) J d (a g) i) ∨
  U < ∑ g, v23833Partial (S g) J d (a g) i

/-- All retained hull maxima obey both caps at *every* point.
The input scores remain fixed after deleting cells. -/
theorem v23833_retained_caps [Fintype Cell] [Fintype G]
    (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (T U : ℝ≥0)
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (x : Ω) :
    let m := fun g => v23833Max ((S g).filter (V23833Retained J d (V23833Bad S J d a T U))) J (a g) x
    (∀ g, m g ≤ T) ∧ (∑ g, m g) ≤ U := by
  classical
  let bad := V23833Bad S J d a T U
  let R := (Finset.univ : Finset Cell).filter (fun i => V23833Retained J d bad i ∧ x ∈ J i)
  let m := fun g => v23833Max ((S g).filter (V23833Retained J d bad)) J (a g) x
  change (∀ g, m g ≤ T) ∧ (∑ g, m g) ≤ U
  by_cases hR : R.Nonempty
  · obtain ⟨i,hi,hmax⟩ := v23833_deepest R d hR
    have hi' := (Finset.mem_filter.mp hi).2
    have hgood : ¬ bad i := hi'.1 i le_rfl Set.Subset.rfl
    have hbound : ∀ g, m g ≤ v23833Partial (S g) J d (a g) i := by
      intro g
      unfold m v23833Max v23833Partial
      apply Finset.sup_le
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hj'' := Finset.mem_filter.mp hj'.1
      have hjR : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj''.2,hj'.2⟩
      have hd := hmax j hjR
      have hs : J i ⊆ J j := by
        by_cases he : j = i
        · subst j; exact Set.Subset.rfl
        · have ho : ¬ Disjoint (J j) (J i) := fun hh =>
            Set.disjoint_left.mp hh hj'.2 hi'.2
          rcases hlam j i he ho with h | h
          · exact h.2
          · omega
      exact Finset.le_sup (f := a g) (Finset.mem_filter.mpr ⟨hj''.1,hd,hs⟩)
    constructor
    · intro g
      exact (hbound g).trans (le_of_not_gt (fun h => hgood (Or.inl ⟨g,h⟩)))
    · exact (Finset.sum_le_sum (fun g _ => hbound g)).trans
        (le_of_not_gt (fun h => hgood (Or.inr h)))
  · have hz : ∀ g, m g = 0 := by
      intro g
      have he : ((S g).filter (V23833Retained J d bad)).filter (fun j => x ∈ J j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have h := Finset.mem_filter.mp hj
        have h' := Finset.mem_filter.mp h.1
        exact hR ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'.2,h.2⟩⟩
      simp [m,v23833Max,he]
    constructor
    · intro g; rw [hz]; exact bot_le
    · simp [hz]

/-- Measure packing from actual nonnegative stack energy on disjoint
first roots. The threshold is finite and positive. -/
theorem v23833_cut_energy [MeasurableSpace Ω] [Fintype Cell]
    (μ : Measure Ω) (J : Cell → Set Ω) (d : Cell → ℕ) (bad : Cell → Prop)
    (f : Ω → ℝ≥0∞) (T : ℝ≥0∞) (hT0 : T ≠ 0) (hTf : T ≠ ⊤)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (hcross : ∀ i, V23833First J d bad i → T * μ (J i) ≤ ∫⁻ x in J i, f x ∂μ) :
    (∑ i ∈ v23833Cuts J d bad, μ (J i)) ≤ (∫⁻ x, f x ∂μ) / T := by
  classical
  let S := v23833Cuts J d bad
  have hdis : Set.PairwiseDisjoint (S : Set Cell) J := by
    intro i hi j hj hne
    exact v23833_first_disjoint J d bad hlam i j hne
      ((v23833_mem_cuts J d bad i).mp hi) ((v23833_mem_cuts J d bad j).mp hj)
  have hmass : (∑ i ∈ S, ∫⁻ x in J i, f x ∂μ) ≤ ∫⁻ x, f x ∂μ := by
    rw [← lintegral_biUnion_finset hdis (fun i _ => hm i)]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have h : T * (∑ i ∈ S, μ (J i)) ≤ ∫⁻ x, f x ∂μ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun i hi => hcross i ((v23833_mem_cuts J d bad i).mp hi))).trans hmass
  exact (ENNReal.le_div_iff_mul_le hT0 hTf).2 (by simpa [mul_comm] using h)

/-- Weak L1 for a finite hull maximum of actual normalized stack energies.
Only the cells in the original hull enter the high-average event. -/
theorem v23833_full_max_weak [MeasurableSpace Ω] [Fintype Cell]
    (μ : Measure Ω) (S : Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : Cell → ℝ≥0) (f : Ω → ℝ≥0∞) (T : ℝ≥0) (hT : T ≠ 0)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (havg : ∀ i ∈ S, (a i : ℝ≥0∞) * μ (J i) ≤ ∫⁻ x in J i, f x ∂μ) :
    μ {x | T < v23833Max S J a x} ≤ (∫⁻ x, f x ∂μ) / (T : ℝ≥0∞) := by
  classical
  let bad := fun i => i ∈ S ∧ T < a i
  let B := v23833Cuts J d bad
  have hcov : {x | T < v23833Max S J a x} ⊆ ⋃ i ∈ B, J i := by
    intro x hx
    have hex : ∃ i ∈ S, x ∈ J i ∧ T < a i := by
      by_contra hn
      have hh : v23833Max S J a x ≤ T := by
        unfold v23833Max
        apply Finset.sup_le
        intro i hi
        have h := Finset.mem_filter.mp hi
        exact le_of_not_gt (fun ht => hn ⟨i,h.1,h.2,ht⟩)
      exact (not_lt_of_ge hh) hx
    obtain ⟨i,hi,hx',ht⟩ := hex
    obtain ⟨j,hj,hd,hs⟩ := v23833_first_exists J d bad i ⟨hi,ht⟩
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨
      (v23833_mem_cuts J d bad j).mpr hj,hs hx'⟩⟩
  have hpack := v23833_cut_energy μ J d bad f (T : ℝ≥0∞)
    (by exact_mod_cast hT) (by simp) hm hlam (by
      intro i hi
      have ht : (T : ℝ≥0∞) ≤ (a i : ℝ≥0∞) := by exact_mod_cast hi.1.2.le
      exact (_root_.mul_le_mul_left ht (μ (J i))).trans (havg i hi.1.1))
  calc
    _ ≤ μ (⋃ i ∈ B, J i) := measure_mono hcov
    _ ≤ ∑ i ∈ B, μ (J i) := by
      first | exact measure_biUnion_finset_le _ _ | exact measure_biUnion_finset_le _ | exact?
    _ ≤ _ := hpack

/-- The laminar hypothesis holds for the actual shifted dyadic lattice.
Depths of a finite rooted subtree are reindexed by a common integer offset. -/
theorem v23833_dyadic_laminar (L : V41Lattice) (cell : Cell → V41Cell)
    (hc : Function.Injective cell) (d : Cell → ℕ) (base : ℤ)
    (hd : ∀ i, (d i : ℤ) + base = (cell i).1)
    (i j : Cell) (hne : i ≠ j)
    (ho : ¬ Disjoint (v41Interval L (cell i)) (v41Interval L (cell j))) :
    (d i < d j ∧ v41Interval L (cell j) ⊆ v41Interval L (cell i)) ∨
    (d j < d i ∧ v41Interval L (cell i) ⊆ v41Interval L (cell j)) := by
  classical
  have hex : ∃ x, x ∈ v41Interval L (cell i) ∧ x ∈ v41Interval L (cell j) := by
    by_contra hn
    apply ho
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hn ⟨x,hx,hy⟩
  obtain ⟨x,hx,hy⟩ := hex
  have hi := hd i
  have hj := hd j
  rcases lt_trichotomy (d i) (d j) with h | h | h
  · exact Or.inl ⟨h,Native.cell_subset_of_overlap L (cell j) (cell i) (by omega) ⟨x,hy,hx⟩⟩
  · exact False.elim (ho (Native.cell_disjoint L (cell i) (cell j) (by omega)
      (fun he => hne (hc he))))
  · exact Or.inr ⟨h,Native.cell_subset_of_overlap L (cell i) (cell j) (by omega) ⟨x,hx,hy⟩⟩

/-- The cell partial maximum is dominated by the full maximum at each
point of the cell. This uses the original hull, even below a later cut. -/
theorem v23833_partial_le_full (S : Finset Cell) (J : Cell → Set Ω)
    (d : Cell → ℕ) (a : Cell → ℝ≥0) (i : Cell) (x : Ω) (hx : x ∈ J i) :
    v23833Partial S J d a i ≤ v23833Max S J a x := by
  classical
  unfold v23833Partial v23833Max
  apply Finset.sup_le
  intro j hj
  have h := Finset.mem_filter.mp hj
  exact Finset.le_sup (f := a) (Finset.mem_filter.mpr ⟨h.1,h.2.2 hx⟩)

/-- Domination by the full-tree distributional events used on p.61.
The second event uses the truncated maxima, not the untruncated sum. -/
theorem v23833_cross_event [Fintype G] (S : G → Finset Cell)
    (J : Cell → Set Ω) (d : Cell → ℕ) (a : G → Cell → ℝ≥0)
    (T U : ℝ≥0) (i : Cell) (x : Ω) (hx : x ∈ J i)
    (hb : V23833Bad S J d a T U i) :
    (∃ g, T < v23833Max (S g) J (a g) x) ∨
      U < ∑ g, min T (v23833Max (S g) J (a g) x) := by
  classical
  by_cases h : ∃ g, T < v23833Max (S g) J (a g) x
  · exact Or.inl h
  · have ht : ∀ g, v23833Max (S g) J (a g) x ≤ T :=
      fun g => le_of_not_gt (fun hh => h ⟨g,hh⟩)
    rcases hb with ⟨g,hg⟩ | hb
    · exact False.elim (h ⟨g,hg.trans_le (v23833_partial_le_full (S g) J d (a g) i x hx)⟩)
    · apply Or.inr
      refine hb.trans_le (Finset.sum_le_sum (fun g _ => ?_))
      rw [min_eq_right (ht g)]
      exact v23833_partial_le_full (S g) J d (a g) i x hx

/-- The total length of the actual common first roots is bounded by the
measure of the two original distributional events. The latter is then
estimated by weak L1 and the truncated-integral Markov bound. -/
theorem v23833_common_cut_charge [MeasurableSpace Ω] [Fintype Cell] [Fintype G]
    (μ : Measure Ω) (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (T U : ℝ≥0)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j)) :
    (∑ i ∈ v23833Cuts J d (V23833Bad S J d a T U), μ (J i)) ≤
      μ {x | (∃ g, T < v23833Max (S g) J (a g) x) ∨
        U < ∑ g, min T (v23833Max (S g) J (a g) x)} := by
  classical
  let bad := V23833Bad S J d a T U
  let B := v23833Cuts J d bad
  have hd : Set.PairwiseDisjoint (B : Set Cell) J := by
    intro i hi j hj hne
    exact v23833_first_disjoint J d bad hlam i j hne
      ((v23833_mem_cuts J d bad i).mp hi) ((v23833_mem_cuts J d bad j).mp hj)
  have hc : (⋃ i ∈ B, J i) ⊆ {x | (∃ g, T < v23833Max (S g) J (a g) x) ∨
        U < ∑ g, min T (v23833Max (S g) J (a g) x)} := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hB,hx'⟩ := Set.mem_iUnion.mp hi
    exact v23833_cross_event S J d a T U i x hx' ((v23833_mem_cuts J d bad i).mp hB).1
  have hsum : (∫⁻ x in ⋃ i ∈ B, J i, (1 : ℝ≥0∞) ∂μ) =
      ∑ i ∈ B, ∫⁻ x in J i, (1 : ℝ≥0∞) ∂μ :=
    lintegral_biUnion_finset hd (fun i _ => hm i) (fun _ : Ω => (1 : ℝ≥0∞))
  have he : μ (⋃ i ∈ B, J i) = ∑ i ∈ B, μ (J i) := by
    simpa using hsum
  rw [← he]
  exact measure_mono hc

#print axioms v23833_first_exists
#print axioms v23833_first_disjoint
#print axioms v23833_removed_iff
#print axioms v23833_mem_cuts
#print axioms v23833_partial_mono
#print axioms v23833_deepest
#print axioms v23833_retained_caps
#print axioms v23833_cut_energy
#print axioms v23833_full_max_weak
#print axioms v23833_dyadic_laminar
#print axioms v23833_partial_le_full
#print axioms v23833_cross_event
#print axioms v23833_common_cut_charge
end OpenAI086
