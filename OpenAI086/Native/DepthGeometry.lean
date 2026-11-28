import OpenAI086.Native.CellMeasure

/-! The native maximal supremum dominates each actual local norm.
No maximal-function boundedness or reference result is used. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

theorem local_norm_le_Mq (L : V41Lattice) (I : V41Cell) {q x : ℝ}
    (hq : 0 < q) (hx : x ∈ v41Interval L I) (f : ℝ → ℂ)
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    v41LocalNorm L I (ENNReal.ofReal q) f ≤ v41Mq q f x := by
  have hr := L.scale_pos I.1
  have hm := cell_memLp L I hf
  unfold v41LocalNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hq.le, lintegral_smul_measure, smul_eq_mul]
  have hgn (y : ℝ) : ‖f y‖ₑ ^ q = ENNReal.ofReal (Real.rpow ‖f y‖ q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
  simp_rw [hgn]
  unfold v41Mq
  apply le_sSup
  refine ⟨v41Left L I, v41Left L I + L.scale I.1, by linarith,
    hx.1, hx.2.le, ?_⟩
  rw [add_sub_cancel_left, v41Interval, Measure.restrict_congr_set Ico_ae_eq_Icc]

-- Actual half-open interval measure and disjointness of same-depth cells.
theorem cell_disjoint (L : V41Lattice) (I J : V41Cell)
    (hd : I.1 = J.1) (hne : I ≠ J) :
    Disjoint (v41Interval L I) (v41Interval L J) := by
  have hidx : I.2 ≠ J.2 := fun h => hne (Prod.ext hd h)
  rw [Set.disjoint_left]
  intro x hx hy
  change v41Left L I ≤ x ∧ x < v41Left L I + L.scale I.1 at hx
  change v41Left L J ≤ x ∧ x < v41Left L J + L.scale J.1 at hy
  unfold v41Left at hx hy
  rw [← hd] at hy
  rcases lt_or_gt_of_ne hidx with h | h
  · have hh : (I.2 : ℝ) + 1 ≤ (J.2 : ℝ) := by exact_mod_cast (show I.2 + 1 ≤ J.2 by omega)
    have hmul := mul_le_mul_of_nonneg_right hh (L.scale_pos I.1).le
    nlinarith [hx.2, hy.1]
  · have hh : (J.2 : ℝ) + 1 ≤ (I.2 : ℝ) := by exact_mod_cast (show J.2 + 1 ≤ I.2 by omega)
    have hmul := mul_le_mul_of_nonneg_right hh (L.scale_pos I.1).le
    nlinarith [hy.2, hx.1]

end OpenAI086.Native
#print axioms OpenAI086.Native.local_norm_le_Mq
#print axioms OpenAI086.Native.cell_disjoint
