import Mathlib

/-!
# Lemma 4.9: cell averages (pp. 23 and 26)

For `L ≥ 1` the proof of Lemma 4.9 uses the cell averages
`g_L(k) = L ∫_{k/L}^{(k+1)/L} g`, `0 ≤ k < L`, and two facts about them:

* `cell_L1` (p. 23): `L⁻¹ ∑_k |g_L(k) − b_L(k)| ≤ ‖g − b‖_{L¹[0,1)}`;
* `floor_cells` (p. 26, "exact cell averaging"):
  `∫₀¹ g(y) a(⌊L y⌋) dy = L⁻¹ ∑_k g_L(k) a(k)` for any `a : ℤ → ℂ`.
-/

namespace OpenAI086.Manuscript.Cells

open MeasureTheory Set Finset

noncomputable section

/-- The cell average `g_L(k) = L ∫_{k/L}^{(k+1)/L} g`. -/
def cellAvg (g : ℝ → ℂ) (L k : ℕ) : ℂ :=
  (L : ℂ) * ∫ y in ((k : ℕ) : ℝ) / L..((k + 1 : ℕ) : ℝ) / L, g y

variable {L : ℕ} (hL : 0 < L)
include hL

theorem cell_le (k : ℕ) : ((k : ℕ) : ℝ) / L ≤ ((k + 1 : ℕ) : ℝ) / L := by
  have : (0 : ℝ) < L := by exact_mod_cast hL
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) this.le

theorem cell_sub {k : ℕ} (hk : k < L) :
    [[((k : ℕ) : ℝ) / L, ((k + 1 : ℕ) : ℝ) / L]] ⊆ [[(0 : ℝ), 1]] := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) / L := by positivity
  have h1 : ((k + 1 : ℕ) : ℝ) / L ≤ 1 := by
    rw [div_le_one hL']
    exact_mod_cast hk
  apply uIcc_subset_uIcc
  · rw [uIcc_of_le zero_le_one]
    exact ⟨h0, (cell_le hL k).trans h1⟩
  · rw [uIcc_of_le zero_le_one]
    exact ⟨h0.trans (cell_le hL k), h1⟩

theorem cells_ends : ((0 : ℕ) : ℝ) / L = 0 ∧ ((L : ℕ) : ℝ) / L = 1 := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  exact ⟨by simp, div_self hL'⟩

/-- **The `L¹` bound for cell averages.** -/
theorem cell_L1 (g b : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 1)
    (hb : IntervalIntegrable b volume 0 1) :
    (1 / (L : ℝ)) * ∑ k ∈ range L, ‖cellAvg g L k - cellAvg b L k‖ ≤
      ∫ y in (0 : ℝ)..1, ‖g y - b y‖ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hgk : ∀ k < L, IntervalIntegrable g volume (((k : ℕ) : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) :=
    fun k hk => hg.mono_set (cell_sub hL hk)
  have hbk : ∀ k < L, IntervalIntegrable b volume (((k : ℕ) : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) :=
    fun k hk => hb.mono_set (cell_sub hL hk)
  have step : ∀ k ∈ range L, (1 / (L : ℝ)) * ‖cellAvg g L k - cellAvg b L k‖ ≤
      ∫ y in ((k : ℕ) : ℝ) / L..((k + 1 : ℕ) : ℝ) / L, ‖g y - b y‖ := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    unfold cellAvg
    rw [← mul_sub, ← intervalIntegral.integral_sub (hgk k hk') (hbk k hk'), norm_mul, Complex.norm_natCast,
      ← mul_assoc, one_div, inv_mul_cancel₀ hL'.ne', one_mul]
    exact intervalIntegral.norm_integral_le_integral_norm (cell_le hL k)
  calc (1 / (L : ℝ)) * ∑ k ∈ range L, ‖cellAvg g L k - cellAvg b L k‖
      = ∑ k ∈ range L, (1 / (L : ℝ)) * ‖cellAvg g L k - cellAvg b L k‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ range L, ∫ y in ((k : ℕ) : ℝ) / L..((k + 1 : ℕ) : ℝ) / L, ‖g y - b y‖ :=
        Finset.sum_le_sum step
    _ = ∫ y in ((0 : ℕ) : ℝ) / L..((L : ℕ) : ℝ) / L, ‖g y - b y‖ :=
        intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => ((k : ℕ) : ℝ) / L)
          fun k hk => ((hgk k hk).sub (hbk k hk)).norm
    _ = ∫ y in (0 : ℝ)..1, ‖g y - b y‖ := by rw [(cells_ends hL).1, (cells_ends hL).2]

/-- On the open cell, `⌊L y⌋ = k`. -/
theorem floor_on_cell {k : ℕ} {y : ℝ} (h1 : ((k : ℕ) : ℝ) / L < y)
    (h2 : y < ((k + 1 : ℕ) : ℝ) / L) : ⌊(L : ℝ) * y⌋ = (k : ℤ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Int.floor_eq_iff]
  rw [div_lt_iff₀ hL'] at h1
  rw [lt_div_iff₀ hL'] at h2
  push_cast at h2 ⊢
  constructor <;> nlinarith

/-- **Exact cell averaging**: `∫₀¹ g(y) a(⌊L y⌋) dy = L⁻¹ ∑_k g_L(k) a(k)`. -/
theorem floor_cells (g : ℝ → ℂ) (a : ℤ → ℂ) (hg : IntervalIntegrable g volume 0 1) :
    ∫ y in (0 : ℝ)..1, g y * a ⌊(L : ℝ) * y⌋ =
      ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ k ∈ range L, cellAvg g L k * a k := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hgk : ∀ k < L, IntervalIntegrable g volume (((k : ℕ) : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) :=
    fun k hk => hg.mono_set (cell_sub hL hk)
  -- on each cell the integrand agrees a.e. with `g · a(k)`
  have hae : ∀ k : ℕ, ∀ᵐ y ∂volume, y ∈ Ι (((k : ℕ) : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) →
      g y * a ⌊(L : ℝ) * y⌋ = g y * a k := by
    intro k
    filter_upwards [Measure.ae_ne volume (((k + 1 : ℕ) : ℝ) / L)] with y hy hmem
    rw [uIoc_of_le (cell_le hL k)] at hmem
    rw [floor_on_cell hL hmem.1 (lt_of_le_of_ne hmem.2 hy)]
  have hint : ∀ k < L, IntervalIntegrable (fun y => g y * a ⌊(L : ℝ) * y⌋) volume
      (((k : ℕ) : ℝ) / L) (((k + 1 : ℕ) : ℝ) / L) := by
    intro k hk
    refine ((hgk k hk).mul_const (a k)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae k] with y hy hmem
    exact (hy hmem).symm
  have hcell : ∀ k : ℕ, ∫ y in ((k : ℕ) : ℝ) / L..((k + 1 : ℕ) : ℝ) / L, g y * a ⌊(L : ℝ) * y⌋ =
      ((1 / (L : ℝ) : ℝ) : ℂ) * (cellAvg g L k * a k) := by
    intro k
    rw [intervalIntegral.integral_congr_ae (hae k), intervalIntegral.integral_mul_const]
    unfold cellAvg
    have hLc0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hLc : ((1 / (L : ℝ) : ℝ) : ℂ) * (L : ℂ) = 1 := by
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, one_div,
        inv_mul_cancel₀ hLc0]
    calc (∫ y in ((k : ℕ) : ℝ) / L..((k + 1 : ℕ) : ℝ) / L, g y) * a k
        = (((1 / (L : ℝ) : ℝ) : ℂ) * (L : ℂ)) *
            ((∫ y in ((k : ℕ) : ℝ) / L..((k + 1 : ℕ) : ℝ) / L, g y) * a k) := by
          rw [hLc, one_mul]
      _ = _ := by ring
  calc ∫ y in (0 : ℝ)..1, g y * a ⌊(L : ℝ) * y⌋
      = ∫ y in ((0 : ℕ) : ℝ) / L..((L : ℕ) : ℝ) / L, g y * a ⌊(L : ℝ) * y⌋ := by
        rw [(cells_ends hL).1, (cells_ends hL).2]
    _ = ∑ k ∈ range L, ∫ y in ((k : ℕ) : ℝ) / L..((k + 1 : ℕ) : ℝ) / L,
          g y * a ⌊(L : ℝ) * y⌋ :=
        (intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => ((k : ℕ) : ℝ) / L) hint).symm
    _ = ∑ k ∈ range L, ((1 / (L : ℝ) : ℝ) : ℂ) * (cellAvg g L k * a k) :=
        Finset.sum_congr rfl fun k _ => hcell k
    _ = ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ k ∈ range L, cellAvg g L k * a k :=
        (Finset.mul_sum _ _ _).symm

end

end OpenAI086.Manuscript.Cells

#print axioms OpenAI086.Manuscript.Cells.floor_cells
