import OpenAI086.Section09_SparseCounting.ColoredProgressions

/-! V117: instantiate greedy block construction on actual sparse scales.
This uses the finite recursion from V54 and makes the cap and the
completed-block mass assertions consequences of the actual density cut. -/
namespace OpenAI086

variable {gap : ℝ}

noncomputable def v117SparseScales {d : ℕ} (D : V116ProgressionData d) (δ : ℝ) : Finset ℤ := by
  classical
  exact D.scales.filter (fun s => (D.count s:ℝ) ≤ δ*D.M^2)

/-- Descending input is processed from the right. The output stays in
decreasing reciprocal-scale order, as required for future blocks.
The possibly unfinished block is first. -/
noncomputable def v117CountingBlocks {d : ℕ} (D : V116ProgressionData d) (α δ : ℝ) : List (List ℤ) :=
  v54GreedyBlocks (fun s => (D.count s:ℝ)) (α*D.M^2)
    ((v117SparseScales D δ).sort (· ≥ ·))

theorem v117_counting_blocks_flatten {d : ℕ} (D : V116ProgressionData d) (α δ : ℝ) :
    (v117CountingBlocks D α δ).flatten = (v117SparseScales D δ).sort (· ≥ ·) := by
  unfold v117CountingBlocks
  exact v54_greedy_flatten _ _ _

/-- Exact mass bounds on the real tuple counts for the constructed blocks. -/
theorem v117_counting_blocks_mass {d : ℕ} (D : V116ProgressionData d)
    (α δ : ℝ) (hδα : δ ≤ α) :
    (∀ b ∈ v117CountingBlocks D α δ,
      (b.map (fun s => (D.count s:ℝ))).sum ≤ α*D.M^2) ∧
    (∀ b ∈ (v117CountingBlocks D α δ).tail,
      (α-δ)*D.M^2 < (b.map (fun s => (D.count s:ℝ))).sum) := by
  classical
  have hcap : δ*D.M^2 ≤ α*D.M^2 := mul_le_mul_of_nonneg_right hδα (sq_nonneg _)
  have hw : ∀ s ∈ (v117SparseScales D δ).sort (· ≥ ·),
      (D.count s:ℝ) ≤ δ*D.M^2 := by
    intro s hs
    have hmem : s ∈ v117SparseScales D δ := by simpa using hs
    exact (Finset.mem_filter.mp hmem).2
  have h := v54_greedy_mass_bounds (fun s => (D.count s:ℝ)) (α*D.M^2)
    (δ*D.M^2) hcap _ hw
  rw [show α*D.M^2-δ*D.M^2=(α-δ)*D.M^2 by ring] at h
  exact h

/-- The restricted mass bound is inherited from the actual tuple-count theorem. -/
theorem v117_sparse_total_mass {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (δ : ℝ)
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) :
    (∑ s ∈ v117SparseScales D δ, (D.count s:ℝ)) ≤ D.L*D.M^2 := by
  classical
  calc
    _ ≤ ∑ s ∈ D.scales, (D.count s:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro s _ _
      positivity
    _ ≤ _ := v116_actual_total_mass D Cres H i j hi hj hij

end OpenAI086
