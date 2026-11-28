import OpenAI086.Native.DepthGeometry

/-! Three shifted lattices from the one-third construction in Lemma 2.4,
p. 5. Their signs alternate with depth, ensuring nesting. The precise
assignment of every translate of W to a cell with a uniform interior
margin, and the bounded multiplicity of that assignment, remain open.
Source candidates pending the pinned Lean kernel. -/
noncomputable section
namespace OpenAI086.Native

/-- The actual lengths r = r0 · 2^(−n), at all integer depths. -/
def outerDyadicScale (r0 : ℝ) (n : ℤ) : ℝ := r0 * (2 : ℝ)^(-n : ℤ)

theorem outer_dyadic_scale_pos (r0 : ℝ) (hr : 0 < r0) (n : ℤ) :
    0 < outerDyadicScale r0 n := by
  unfold outerDyadicScale
  positivity

theorem outer_dyadic_scale_half (r0 : ℝ) (n : ℤ) :
    outerDyadicScale r0 (n+1) = outerDyadicScale r0 n / 2 := by
  unfold outerDyadicScale
  rw [show -(n+1) = -n + (-1 : ℤ) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [div_eq_mul_inv, mul_assoc]

/-- Integer signs for the two noncentral lattices. -/
def outerParitySign (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

theorem outer_parity_sign_next (n : ℤ) : outerParitySign (n+1) = -outerParitySign n := by
  unfold outerParitySign
  by_cases h : n % 2 = 0
  · have hn : (n+1) % 2 ≠ 0 := by omega
    simp [h, hn]
  · have hn : (n+1) % 2 = 0 := by omega
    simp [h, hn]

/-- k=0 gives the central grid, k=±1 gives the two shifted grids.
The construction is valid for any integer k; only these three are needed. -/
def outerShiftedLattice (r0 : ℝ) (hr : 0 < r0) (k : ℤ) : V41Lattice where
  scale := outerDyadicScale r0
  offset := fun n => (k : ℝ) * (outerParitySign n : ℝ) * outerDyadicScale r0 n / 3
  scale_pos := outer_dyadic_scale_pos r0 hr
  half_scale := outer_dyadic_scale_half r0
  nested_boundary := by
    intro n
    refine ⟨k * outerParitySign n, ?_⟩
    rw [outer_parity_sign_next, outer_dyadic_scale_half]
    push_cast
    ring

/-- At any fixed depth the offsets are exactly 0 and ±r/3, possibly
interchanging the two shifted grids at the next depth. -/
theorem outer_three_offsets (r0 : ℝ) (hr : 0 < r0) (n : ℤ) :
    (outerShiftedLattice r0 hr 0).offset n = 0 ∧
    (((outerShiftedLattice r0 hr 1).offset n = outerDyadicScale r0 n/3 ∧
      (outerShiftedLattice r0 hr (-1)).offset n = -outerDyadicScale r0 n/3) ∨
     ((outerShiftedLattice r0 hr 1).offset n = -outerDyadicScale r0 n/3 ∧
      (outerShiftedLattice r0 hr (-1)).offset n = outerDyadicScale r0 n/3)) := by
  by_cases h : n % 2 = 0
  · simp [outerShiftedLattice, outerParitySign, h]
  · simp [outerShiftedLattice, outerParitySign, h]

end OpenAI086.Native
#print axioms OpenAI086.Native.outerShiftedLattice
#print axioms OpenAI086.Native.outer_three_offsets
