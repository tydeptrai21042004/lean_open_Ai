import OpenAI086.Native.OuterKernel

/-! Lemma 2.4, p. 5: construct the partition of unity ω from a smooth
step χ via ω(X)=χ(X)−χ(X−1). This is a choice of the Gevrey cutoff
allowed by the paper. The telescoping identities are exact for all jet
orders, on a finite interval of translates containing the support.
The existence of a Gevrey step with the specified jets and quantitative
bounds is still a separate analytic obligation. Uncompiled candidates. -/
noncomputable section
namespace OpenAI086.Native
open scoped BigOperators

/-- The derivative jets of the compactly supported partition function. -/
def outerPartitionJet (χ : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  χ k x - χ k (x-1)

theorem outer_partition_derivative (χ : ℕ → ℝ → ℝ)
    (hχ : ∀ k x, HasDerivAt (χ k) (χ (k+1) x) x) (k : ℕ) (x : ℝ) :
    HasDerivAt (outerPartitionJet χ k) (outerPartitionJet χ (k+1) x) x := by
  have hline : HasDerivAt (fun t : ℝ => t-1) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
  have h := (hχ k x).sub ((hχ k (x-1)).comp x hline)
  simpa [outerPartitionJet, Function.comp_def] using h

/-- A step equal to zero on (-∞,0] and constant on [1,∞) gives ω
with support in [0,2] at every derivative order. -/
theorem outer_partition_support (χ : ℕ → ℝ → ℝ)
    (hleft : ∀ k x, x ≤ 0 → χ k x = 0)
    (hright : ∀ k x, 1 ≤ x → χ k x = if k=0 then 1 else 0)
    (k : ℕ) (x : ℝ) (hx : x ≤ 0 ∨ 2 ≤ x) :
    outerPartitionJet χ k x = 0 := by
  unfold outerPartitionJet
  rcases hx with hx | hx
  · rw [hleft k x hx, hleft k (x-1) (by linarith), sub_self]
  · rw [hright k x (by linarith), hright k (x-1) (by linarith), sub_self]

/-- The exact spatial telescoping identity before any cutoff estimates.
The translates are m0, m0+1, ..., m0+N-1. -/
theorem outer_partition_telescope (χ : ℕ → ℝ → ℝ) (k : ℕ)
    (X : ℝ) (m0 : ℤ) (N : ℕ) :
    (∑ i ∈ Finset.range N, outerPartitionJet χ k (X-(m0 : ℝ)-(i : ℝ))) =
      χ k (X-(m0 : ℝ)) - χ k (X-(m0 : ℝ)-(N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [outerPartitionJet, Nat.cast_succ]
    rw [show X-(m0 : ℝ)-(N : ℝ)-1 = X-(m0 : ℝ)-((N : ℝ)+1) by ring]
    ring

/-- Choose integer endpoints so that both endpoint step values are
constant. All translates outside the range vanish (for every jet). -/
theorem outer_partition_window (X : ℝ) :
    ∃ m0 : ℤ, ∃ N : ℕ, 1 ≤ X-(m0 : ℝ) ∧
      X-(m0 : ℝ)-(N : ℝ) ≤ 0 ∧
      ∀ m : ℤ, m < m0 ∨ m0+(N : ℤ) ≤ m →
        X-(m : ℝ) ≤ 0 ∨ 2 ≤ X-(m : ℝ) := by
  have hlo := Int.floor_le X
  have hhi := Int.lt_floor_add_one X
  refine ⟨⌊X⌋-2, 4, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · intro m hm
    rcases hm with hm | hm
    · right
      have hh : (m : ℝ) ≤ ((⌊X⌋ : ℤ) : ℝ) - 2 := by
        exact_mod_cast (show m ≤ ⌊X⌋-2 by omega)
      linarith
    · left
      have hh : ((⌊X⌋ : ℤ) : ℝ) + 2 ≤ (m : ℝ) := by
        exact_mod_cast (show ⌊X⌋+2 ≤ m by omega)
      linarith

/-- Derive all differentiated partition identities from the single
step construction; no independent assumptions on the sums of ω', ω'',
ω''' are needed. -/
theorem outer_partition_all_jets (χ : ℕ → ℝ → ℝ)
    (hleft : ∀ k x, x ≤ 0 → χ k x = 0)
    (hright : ∀ k x, 1 ≤ x → χ k x = if k=0 then 1 else 0)
    (X : ℝ) (m0 : ℤ) (N : ℕ) (hl : 1 ≤ X-(m0 : ℝ))
    (hr : X-(m0 : ℝ)-(N : ℝ) ≤ 0) (k : ℕ) :
    (∑ i ∈ Finset.range N, outerPartitionJet χ k (X-(m0 : ℝ)-(i : ℝ))) =
      if k=0 then 1 else 0 := by
  rw [outer_partition_telescope, hright k _ hl, hleft k _ hr, sub_zero]

/-- The actual spatial summation of W for all nonzero translates.
The differentiated partition identities follow from telescoping. -/
theorem outer_kernel_spatial_sum_from_step (χ φ : ℕ → ℝ → ℝ)
    (hleft : ∀ k x, x ≤ 0 → χ k x = 0)
    (hright : ∀ k x, 1 ≤ x → χ k x = if k=0 then 1 else 0)
    (X S : ℝ) :
    ∃ m0 : ℤ, ∃ N : ℕ,
      (∑ i ∈ Finset.range N,
        outerKernel (outerPartitionJet χ) φ (X-(m0 : ℝ)-(i : ℝ)) S) = φ 4 S ∧
      ∀ m : ℤ, m < m0 ∨ m0+(N : ℤ) ≤ m →
        outerKernel (outerPartitionJet χ) φ (X-(m : ℝ)) S = 0 := by
  obtain ⟨m0,N,hl,hr,houtside⟩ := outer_partition_window X
  have h := outer_partition_all_jets χ hleft hright X m0 N hl hr
  refine ⟨m0,N,?_,?_⟩
  · calc
      _ = (∑ i ∈ Finset.range N, outerPartitionJet χ 0 (X-(m0 : ℝ)-(i : ℝ)))*φ 4 S -
          6*(∑ i ∈ Finset.range N, outerPartitionJet χ 1 (X-(m0 : ℝ)-(i : ℝ)))*φ 3 S +
          11*(∑ i ∈ Finset.range N, outerPartitionJet χ 2 (X-(m0 : ℝ)-(i : ℝ)))*φ 2 S -
          6*(∑ i ∈ Finset.range N, outerPartitionJet χ 3 (X-(m0 : ℝ)-(i : ℝ)))*φ 1 S := by
        simp only [outerKernel, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
      _ = _ := by rw [h 0,h 1,h 2,h 3]; norm_num
  · intro m hm
    have hz (k : ℕ) := outer_partition_support χ hleft hright k _ (houtside m hm)
    simp [outerKernel, hz]

end OpenAI086.Native
#print axioms OpenAI086.Native.outer_kernel_spatial_sum_from_step
