import OpenAI086.Combined.Localization

/-! Section 6.6, equation (15): restrict the exact transfer defect to
near bands before taking its absolute value. The coupled far-band
estimate and the analytic short-block estimate of Section 7 are not
replaced by this coefficient estimate. -/
namespace OpenAI086
open scoped BigOperators

noncomputable def v217BandGap {P : ℕ} (i j : Fin (P+1)) : ℝ :=
  |(i.val : ℝ) - (j.val : ℝ)|

/-- Quantitative coefficient for the coupled near-band terms, including
the terminal complementary band. -/
theorem v217_near_band_weight (P : ℕ) (i j : Fin (P+1)) (W : ℝ)
    (hP : 0 < P) (hgap : v217BandGap i j ≤ W) :
    |v24BandWeight P j - v24BandWeight P i| ≤ W/(P:ℝ) := by
  rw [v24_band_weight_difference, abs_div, abs_of_pos (by exact_mod_cast hP : 0 < (P:ℝ))]
  exact div_le_div_of_nonneg_right hgap (by positivity)

/-- No factor for the number of near bands is introduced by the
coefficient bound: their coupled absolute form sum stays intact. -/
theorem v217_coupled_near_bound (P : ℕ) (W : ℝ) (z : Fin (P+1) → Fin (P+1) → ℂ)
    (hP : 0 < P) :
    ‖∑ i, ∑ j, if v217BandGap i j ≤ W then
      (v24BandWeight P j - v24BandWeight P i) • z i j else 0‖ ≤
      (W/(P:ℝ)) * ∑ i, ∑ j, if v217BandGap i j ≤ W then ‖z i j‖ else 0 := by
  classical
  calc
    _ ≤ ∑ i, ‖∑ j, if v217BandGap i j ≤ W then
          (v24BandWeight P j - v24BandWeight P i) • z i j else 0‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖if v217BandGap i j ≤ W then
          (v24BandWeight P j - v24BandWeight P i) • z i j else 0‖ :=
      Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, (W/(P:ℝ)) * (if v217BandGap i j ≤ W then ‖z i j‖ else 0) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : v217BandGap i j ≤ W
      · simp only [if_pos h, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (v217_near_band_weight P i j W hP h) (norm_nonneg _)
      · simp [h]
    _ = _ := by simp only [Finset.mul_sum]

/-- Exact decomposition of the transfer defect into its coupled near
and far contributions, not an independent estimate of each group. -/
theorem v217_transfer_split (P : ℕ) (W : ℝ) (z : Fin (P+1) → Fin (P+1) → ℂ) :
    (∑ i, ∑ j, (v24BandWeight P j - v24BandWeight P i) • z i j) =
      (∑ i, ∑ j, if v217BandGap i j ≤ W then
        (v24BandWeight P j - v24BandWeight P i) • z i j else 0) +
      (∑ i, ∑ j, if v217BandGap i j ≤ W then 0 else
        (v24BandWeight P j - v24BandWeight P i) • z i j) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v217BandGap i j ≤ W <;> simp [h]

end OpenAI086
