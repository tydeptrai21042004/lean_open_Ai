import OpenAI086.Compat
import OpenAI086.Native.DepthBound

/-! Actual length packing for the first-stop cells in the outer reduction.
The proof applies to any disjoint stopped cells in the parent, so once the
first-crossing construction is built it needs no extra packing assumption. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- A single-slot family of disjoint bad cells whose q-mass exceeds sixteen
times the parent average has total length at most one sixteenth of the root.
The positive root mass case is expressed using its actual integral average. -/
theorem one_slot_stop_packing (L : V41Lattice) (R : V41Cell)
    (S : Finset V41Cell) (g : ℝ → ℝ≥0∞)
    (hsub : ∀ I ∈ S, v41Interval L I ⊆ v41Interval L R)
    (hdis : Set.PairwiseDisjoint (S : Set V41Cell) (v41Interval L))
    (m : ℝ≥0∞) (hm0 : m ≠ 0) (hmfin : m ≠ ⊤)
    (hroot : (∫⁻ x in v41Interval L R, g x) = m * ENNReal.ofReal (L.scale R.1))
    (hbad : ∀ I ∈ S, 16 * m * ENNReal.ofReal (L.scale I.1) ≤
      ∫⁻ x in v41Interval L I, g x) :
    (∑ I ∈ S, ENNReal.ofReal (L.scale I.1)) ≤ ENNReal.ofReal (L.scale R.1) / 16 := by
  have hmass : (∑ I ∈ S, ∫⁻ x in v41Interval L I, g x) ≤
      ∫⁻ x in v41Interval L R, g x := by
    rw [← lintegral_biUnion_finset hdis (fun _ _ => measurableSet_Ico)]
    apply lintegral_mono' _ le_rfl
    apply Measure.restrict_mono
    exact Set.iUnion₂_subset hsub
  have h : 16 * m * (∑ I ∈ S, ENNReal.ofReal (L.scale I.1)) ≤
      m * ENNReal.ofReal (L.scale R.1) := by
    rw [Finset.mul_sum, ← hroot]
    exact (Finset.sum_le_sum hbad).trans hmass
  have h' : m * (16 * (∑ I ∈ S, ENNReal.ofReal (L.scale I.1))) ≤
      m * ENNReal.ofReal (L.scale R.1) := by simpa only [mul_left_comm] using h
  have hh := (ENNReal.mul_le_mul_iff_left hm0 hmfin).mp h'
  exact (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).2 (by simpa [mul_comm] using hh)

/-- Four families of stops may overlap. The union still has the quarter
length bound, because each root is counted at least once in the four sums. -/
theorem four_slot_stop_packing (L : V41Lattice) (R : V41Cell)
    (S : Fin 4 → Finset V41Cell)
    (h : ∀ j, (∑ I ∈ S j, ENNReal.ofReal (L.scale I.1)) ≤
      ENNReal.ofReal (L.scale R.1) / 16) :
    (∑ I ∈ Finset.univ.biUnion S, ENNReal.ofReal (L.scale I.1)) ≤
      ENNReal.ofReal (L.scale R.1) / 4 := by
  classical
  calc
    _ ≤ ∑ j : Fin 4, ∑ I ∈ S j, ENNReal.ofReal (L.scale I.1) := by
      apply v24_sum_biUnion_le_sum
      all_goals positivity
    _ ≤ ∑ _j : Fin 4, ENNReal.ofReal (L.scale R.1) / 16 :=
      Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by simp [Fin.sum_univ_succ, ← ENNReal.mul_div_assoc]; ring

end OpenAI086.Native
#print axioms OpenAI086.Native.one_slot_stop_packing
#print axioms OpenAI086.Native.four_slot_stop_packing
