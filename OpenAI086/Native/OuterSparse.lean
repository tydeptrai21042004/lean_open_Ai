import OpenAI086.Native.OuterGeometry

/-! V93: the measurable good sets and the maximal integral charging
argument of Lemma 2.4. The result below is a genuine Lebesgue measure
estimate, not a finite approximation of the maximal operator. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

def stoppedUnion (L : V41Lattice) (B : Finset V41Cell) : Set ℝ :=
  ⋃ I ∈ B, v41Interval L I

def outerGoodSet (L : V41Lattice) (R : V41Cell) (B : Finset V41Cell) : Set ℝ :=
  v41Interval L R \ stoppedUnion L B

theorem stopped_union_measurable (L : V41Lattice) (B : Finset V41Cell) :
    MeasurableSet (stoppedUnion L B) := by
  classical
  unfold stoppedUnion
  exact MeasurableSet.biUnion_finset B (fun I _ => measurableSet_Ico)

theorem outer_good_measurable (L : V41Lattice) (R : V41Cell) (B : Finset V41Cell) :
    MeasurableSet (outerGoodSet L R B) :=
  measurableSet_Ico.diff (stopped_union_measurable L B)

theorem stopped_union_volume (L : V41Lattice) (B : Finset V41Cell)
    (hd : Set.PairwiseDisjoint (B : Set V41Cell) (v41Interval L)) :
    volume (stoppedUnion L B) = ∑ I ∈ B, ENNReal.ofReal (L.scale I.1) := by
  classical
  have h : (∫⁻ _x in ⋃ I ∈ B, v41Interval L I, (1 : ℝ≥0∞)) =
      ∑ I ∈ B, ∫⁻ _x in v41Interval L I, (1 : ℝ≥0∞) := by
    rw [lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ico)]
  simpa [stoppedUnion, setLIntegral_const, cell_volume] using h

/-- A root loses at most one quarter of its length to its disjoint
first stops. Prove the three-quarter lower bound on the actual good set. -/
theorem outer_good_volume (L : V41Lattice) (R : V41Cell) (B : Finset V41Cell)
    (hd : Set.PairwiseDisjoint (B : Set V41Cell) (v41Interval L))
    (hs : ∀ I ∈ B, v41Interval L I ⊆ v41Interval L R)
    (hpack : (∑ I ∈ B, ENNReal.ofReal (L.scale I.1)) ≤ ENNReal.ofReal (L.scale R.1)/4) :
    (3/4 : ℝ≥0∞) * ENNReal.ofReal (L.scale R.1) ≤ volume (outerGoodSet L R B) := by
  let U := stoppedUnion L B
  let E := outerGoodSet L R B
  let r := ENNReal.ofReal (L.scale R.1)
  have hU : U ⊆ v41Interval L R := Set.iUnion₂_subset hs
  have hE : E ⊆ v41Interval L R := Set.diff_subset
  have hUE : E ∪ U = v41Interval L R := by
    change (v41Interval L R \ U) ∪ U = v41Interval L R
    exact Set.diff_union_of_subset hU
  have huf : volume U ≤ r/4 := by
    change volume (stoppedUnion L B) ≤ _
    rw [stopped_union_volume L B hd]
    exact hpack
  have hefin : volume E ≠ ⊤ := ne_of_lt ((measure_mono hE).trans_lt (by rw [cell_volume]; exact ENNReal.ofReal_lt_top))
  have hufin : volume U ≠ ⊤ := ne_of_lt ((measure_mono hU).trans_lt (by rw [cell_volume]; exact ENNReal.ofReal_lt_top))
  have hrfin : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have h : r ≤ volume E + volume U := by
    calc
      r = volume (E ∪ U) := by rw [hUE, cell_volume]
      _ ≤ _ := measure_union_le E U
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hefin,hufin⟩) h
  rw [ENNReal.toReal_add hefin hufin] at ht
  have hfour : r / 4 ≠ ⊤ := by
    apply ne_of_lt
    calc
      r / 4 ≤ r := ENNReal.div_le_self (by norm_num)
      _ < ⊤ := lt_top_iff_ne_top.mpr hrfin
  have hu := ENNReal.toReal_mono hfour huf
  rw [ENNReal.toReal_div] at hu
  norm_num at hu
  have hreal : (3/4 : ℝ)*r.toReal ≤ (volume E).toReal := by linarith
  change (3/4 : ℝ≥0∞)*r ≤ volume E
  apply (ENNReal.toReal_le_toReal (by simp [hrfin]) hefin).mp
  rw [ENNReal.toReal_mul]
  norm_num <;> exact hreal

/-- Charge the normalized sizes at roots to disjoint measurable good
sets, using the actual uncentered maximal operator of the paper. The
recursive construction of all these sets is a separate obligation. -/
theorem outer_sparse_charge (L : V41Lattice) (R : Finset V41Cell)
    (E : V41Cell → Set ℝ) (q : ℝ) (hq : 0 < q) (f : Fin 4 → ℝ → ℂ)
    (hf : V41CompactInputs q f)
    (hsub : ∀ I ∈ R, E I ⊆ v41Interval L I)
    (hmeas : ∀ I ∈ R, MeasurableSet (E I))
    (hdis : Set.PairwiseDisjoint (R : Set V41Cell) E)
    (hsize : ∀ I ∈ R, (3/4 : ℝ≥0∞)*ENNReal.ofReal (L.scale I.1) ≤ volume (E I)) :
    (∑ I ∈ R, (3/4 : ℝ≥0∞)*ENNReal.ofReal (L.scale I.1) *
      ∏ j, v41LocalNorm L I (ENNReal.ofReal q) (f j)) ≤ v41MaximalIntegral q f := by
  classical
  unfold v41MaximalIntegral
  calc
    _ ≤ ∑ I ∈ R, ∫⁻ x in E I, ∏ j, v41Mq q (f j) x := by
      apply Finset.sum_le_sum
      intro I hI
      let a := ∏ j, v41LocalNorm L I (ENNReal.ofReal q) (f j)
      calc
        _ ≤ volume (E I)*a := mul_le_mul_right (hsize I hI) a
        _ = ∫⁻ _x in E I, a := by rw [setLIntegral_const, mul_comm]
        _ ≤ _ := by
          apply setLIntegral_mono' (hmeas I hI)
          intro x hx
          exact Finset.prod_le_prod fun j _ => local_norm_le_Mq L I hq (hsub I hI hx) (f j) (hf j).2
    _ = ∫⁻ x in ⋃ I ∈ R, E I, ∏ j, v41Mq q (f j) x := by
      rw [lintegral_biUnion_finset hdis hmeas]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- The good sets of recursively chosen roots are disjoint once every
strictly finer overlapping root lies in an earlier root's stopped union.
This criterion uses actual interval geometry rather than a disjointness axiom. -/
theorem outer_good_pairwise (L : V41Lattice) (R : Finset V41Cell)
    (B : V41Cell → Finset V41Cell)
    (hdesc : ∀ I ∈ R, ∀ J ∈ R, I.1 < J.1 → v41Interval L J ⊆ v41Interval L I →
      v41Interval L J ⊆ stoppedUnion L (B I)) :
    Set.PairwiseDisjoint (R : Set V41Cell) (fun I => outerGoodSet L I (B I)) := by
  intro I hI J hJ hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' : x ∈ v41Interval L I := hx.1
  have hy' : x ∈ v41Interval L J := hy.1
  rcases lt_trichotomy I.1 J.1 with h | h | h
  · exact hx.2 (hdesc I hI J hJ h (cell_subset_of_overlap L J I h.le ⟨x,hy',hx'⟩) hy')
  · exact (Set.disjoint_left.mp (cell_disjoint L I J h hne)) hx' hy'
  · exact hy.2 (hdesc J hJ I hI h (cell_subset_of_overlap L I J h.le ⟨x,hx',hy'⟩) hx')

/-- Recover the paper's exact factor 4/3 from the scaled charging bound. -/
theorem outer_sparse_charge_unscaled (L : V41Lattice) (R : Finset V41Cell)
    (E : V41Cell → Set ℝ) (q : ℝ) (hq : 0 < q) (f : Fin 4 → ℝ → ℂ)
    (hf : V41CompactInputs q f)
    (hsub : ∀ I ∈ R, E I ⊆ v41Interval L I)
    (hmeas : ∀ I ∈ R, MeasurableSet (E I))
    (hdis : Set.PairwiseDisjoint (R : Set V41Cell) E)
    (hsize : ∀ I ∈ R, (3/4 : ℝ≥0∞)*ENNReal.ofReal (L.scale I.1) ≤ volume (E I)) :
    (∑ I ∈ R, ENNReal.ofReal (L.scale I.1) *
      ∏ j, v41LocalNorm L I (ENNReal.ofReal q) (f j)) ≤ (4/3 : ℝ≥0∞)*v41MaximalIntegral q f := by
  have h := outer_sparse_charge L R E q hq f hf hsub hmeas hdis hsize
  -- The outer multiplier cancels the positive factor, even if a sum is infinite.
  have hc : (4/3 : ℝ≥0∞)*(3/4) = 1 := by norm_num
  calc
    _ = (4/3 : ℝ≥0∞) * ((3/4 : ℝ≥0∞) *
      (∑ I ∈ R, ENNReal.ofReal (L.scale I.1) *
        ∏ j, v41LocalNorm L I (ENNReal.ofReal q) (f j))) := by rw [← mul_assoc, hc, one_mul]
    _ ≤ _ := by
      apply _root_.mul_le_mul_right _ _
      rw [Finset.mul_sum]
      simpa only [mul_assoc] using h

/-- The geometric and measure-theoretic part of the outer stopping
argument, using actual stopped families and the first-stop packing. -/
theorem outer_charge_from_stops (L : V41Lattice) (R : Finset V41Cell)
    (B : V41Cell → Finset V41Cell) (q : ℝ) (hq : 0 < q)
    (f : Fin 4 → ℝ → ℂ) (hf : V41CompactInputs q f)
    (hsub : ∀ I ∈ R, ∀ J ∈ B I, v41Interval L J ⊆ v41Interval L I)
    (hdis : ∀ I ∈ R, Set.PairwiseDisjoint (B I : Set V41Cell) (v41Interval L))
    (hpack : ∀ I ∈ R, (∑ J ∈ B I, ENNReal.ofReal (L.scale J.1)) ≤ ENNReal.ofReal (L.scale I.1)/4)
    (hdesc : ∀ I ∈ R, ∀ J ∈ R, I.1 < J.1 → v41Interval L J ⊆ v41Interval L I →
      v41Interval L J ⊆ stoppedUnion L (B I)) :
    (∑ I ∈ R, ENNReal.ofReal (L.scale I.1) *
      ∏ j, v41LocalNorm L I (ENNReal.ofReal q) (f j)) ≤ (4/3 : ℝ≥0∞)*v41MaximalIntegral q f := by
  apply outer_sparse_charge_unscaled L R (fun I => outerGoodSet L I (B I)) q hq f hf
  · exact fun _ _ => Set.diff_subset
  · exact fun I _ => outer_good_measurable L I (B I)
  · exact outer_good_pairwise L R B hdesc
  · exact fun I hI => outer_good_volume L I (B I) (hdis I hI) (hsub I hI) (hpack I hI)

end OpenAI086.Native
