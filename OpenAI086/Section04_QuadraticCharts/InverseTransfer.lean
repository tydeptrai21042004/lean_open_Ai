import OpenAI086.Section04_QuadraticCharts.ExactPhaseSplitting
import OpenAI086.PaperProofs.PaperTwoStepLattice
import OpenAI086.PaperProofs.PaperDetectionExtraction

/-! V215: coordinate algebra and exact interpolation in Lemma 4.9.
This module does not construct the LSS inverse witness, prove the Fejér
approximation, or establish the continuous cube limit. -/
noncomputable section
namespace OpenAI086
open scoped BigOperators

section TwoStep
variable {H Z : Type*} [AddCommGroup H] [Module ℝ H]
  [AddCommGroup Z] [Module ℝ Z]

/-- The third unit right difference is exactly the ordinary third
central difference once the horizontal increments are constant. -/
theorem v215_third_right_difference (B : H →ₗ[ℝ] H →ₗ[ℝ] Z)
    (g : ℤ → H × Z) (θ : H) (hθ : ∀ n, (g (n+1)).1-(g n).1 = θ) (n : ℤ) :
    v25RightDifference B (v25RightDifference B (v25RightDifference B g)) n =
      (0, (g (n+1+1+1)).2 - (g (n+1+1)).2 - ((g (n+1+1)).2-(g (n+1)).2) -
        ((g (n+1+1)).2-(g (n+1)).2-((g (n+1)).2-(g n).2))) := by
  rw [v25_right_difference_formula, v25_second_right_difference B g θ hθ (n+1),
    v25_second_right_difference B g θ hθ n]
  apply Prod.ext <;> simp <;> abel

/-- Right multiplication by a horizontal lattice element gives the
exact coordinates used for the nilsequence partition of unity. -/
theorem v215_right_lattice_translation (B : H →ₗ[ℝ] H →ₗ[ℝ] Z)
    (LH : AddSubgroup H) (LZ : AddSubgroup Z)
    (hB : ∀ x ∈ LH, ∀ y ∈ LH, B x y ∈ LZ)
    (z : H) (s : Z) (m : H) (hm : m ∈ LH) :
    (V29TwoStep.v29RightCosetSetoid B (V29TwoStep.v29IntegralSubgroup B LH LZ hB)).r
      (⟨z,s⟩ : V29TwoStep B) (⟨z-m,s-B z m⟩ : V29TwoStep B) := by
  let a : V29TwoStep B := ⟨z,s⟩
  let l : V29TwoStep B := ⟨-m,0⟩
  have hl : l ∈ V29TwoStep.v29IntegralSubgroup B LH LZ hB :=
    ⟨LH.neg_mem hm,LZ.zero_mem⟩
  have he : a*l = (⟨z-m,s-B z m⟩ : V29TwoStep B) := by
    apply V29TwoStep.ext <;> simp [a,l,sub_eq_add_neg,map_neg]
  change a⁻¹*(⟨z-m,s-B z m⟩ : V29TwoStep B) ∈ _
  rw [← he, ← mul_assoc, inv_mul_cancel, one_mul]
  exact hl
end TwoStep

/-- The central Fourier frequency after reducing the horizontal orbit
produces exactly the chart phase of p.24. -/
theorem v215_nilsequence_chart_phase {H : Type*} [AddCommGroup H] [Module ℝ H]
    (C : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (z m : H) (s l : ℝ) :
    s-C z m+l = (s-C z z)+l+C z (z-m) := by
  rw [map_sub]
  ring

/-- Algebra of the enlarged chart on p.25. The sample coordinate m may
be any real number; the support of η will force it to be the floor. -/
theorem v215_floor_phase_identity (lam β K L v m : ℝ) :
    lam*v^2+β*v+v*L-(2*lam+K)*v*(v-m)-(v-m)*L+
      (lam+K)*(v-m)^2-β*(v-m) =
      lam*m^2+β*m+m*(L-K*(v-m)) := by ring

/-- Actual bilinear form version of the floor identity, without
restricting the horizontal oscillation θ. -/
theorem v215_floor_bilinear_identity {H : Type*} [AddCommGroup H] [Module ℝ H]
    (C : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (θ n : H) (lam β v m : ℝ) :
    lam*v^2+β*v+C (v • θ) (v • θ-n)-(2*lam+C θ θ)*v*(v-m) -
      (v-m)*C θ (v • θ-n)+(lam+C θ θ)*(v-m)^2-β*(v-m) =
      lam*m^2+β*m+C (m • θ) (m • θ-n) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub]
  ring

/-- There is exactly one possible lattice cell at a noninteger argument.
At integer arguments no cell passes the open support condition. -/
theorem v215_open_floor_unique (v : ℝ) (m : ℤ)
    (h0 : 0 < v-(m:ℝ)) (h1 : v-(m:ℝ) < 1) : m = ⌊v⌋ := by
  apply le_antisymm
  · exact Int.le_floor.mpr (by linarith)
  · have hf : (⌊v⌋:ℝ) ≤ v := Int.floor_le v
    have hlt : (⌊v⌋:ℝ) < (m:ℝ)+1 := by linarith
    have hcast : ⌊v⌋ < m+1 := by exact_mod_cast hlt
    omega

/-- On a finite sum containing the floor, the open-cell cutoff selects
exactly the floor sample. This also holds at integers, where η(0)=0. -/
theorem v215_floor_selector (s : Finset ℤ) (v : ℝ) (η : ℝ → ℂ) (a : ℤ → ℂ)
    (hm : ⌊v⌋ ∈ s) (hsupp : ∀ t, t ≤ 0 ∨ 1 ≤ t → η t = 0) :
    ∑ m ∈ s, η (v-(m:ℝ))*a m = η (v-(⌊v⌋:ℝ))*a ⌊v⌋ := by
  classical
  apply Finset.sum_eq_single_of_mem ⌊v⌋ hm
  intro m _ hne
  have hz : η (v-(m:ℝ)) = 0 := by
    apply hsupp
    by_contra h
    push_neg at h
    exact hne (v215_open_floor_unique v m h.1 h.2)
  rw [hz,zero_mul]

/-- Quantitative last step of the local detection lemma: if the surviving
separated form exceeds a threshold, one first moment is large. -/
theorem v215_separated_detection {I : Type*} (s : Finset I)
    (c a b : I → ℂ) (D δ : ℝ) (hδ : 0 ≤ δ)
    (hc : ∑ i ∈ s, ‖c i‖ ≤ D) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1)
    (hlarge : D*δ < ‖∑ i ∈ s, c i*(a i*b i)‖) :
    ∃ i ∈ s, δ < ‖a i‖ := by
  obtain ⟨i,hi,h⟩ := v26_weighted_witness s c (fun i => a i*b i) D δ hδ hc hlarge
  rw [norm_mul] at h
  refine ⟨i,hi,?_⟩
  have hle := mul_le_mul_of_nonneg_left (hb i hi) (norm_nonneg (a i))
  simpa only [mul_one] using h.trans_le hle

end OpenAI086
