import OpenAI086.Versioned.PaperV51LSSExternalInterface

/-! The external witness interface in V51 lets the complexity constants
vary with the instance. The paper requires uniform absolute constants.
This strengthened interface retains the original witness and adds explicit
uniform bounds; it is still an open input, not a proof of the inverse theorem
or a construction of the underlying nilmanifold. -/
namespace OpenAI086

noncomputable def v200InverseBudget (C : ℝ) (p : ℕ) (δ : ℝ) : ℝ :=
  C*(1+Real.log (1/δ))^p

def V200UniformLSSInput : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 < C ∧
    ∀ (L : ℕ) [NeZero (16*L)] (f : Fin L → ℂ) (δ : ℝ),
      0 < L → 0 < δ → δ ≤ 1 → (∀ n, ‖f n‖ ≤ 1) →
      δ^8 ≤ v27IntervalCubeRatio L f →
      ∃ w : V51LSSWitness L f δ,
        (w.dimension:ℝ) ≤ v200InverseBudget C p δ ∧
        w.complexity ≤ Real.exp (v200InverseBudget C p δ) ∧
        w.lipschitzNorm ≤ Real.exp (v200InverseBudget C p δ) ∧
        w.epsilon⁻¹ ≤ Real.exp (v200InverseBudget C p δ) ∧
        (∀ x, ‖w.F x‖ ≤ Real.exp (v200InverseBudget C p δ))

/-- The stronger, uniformly quantified input implies the old interface.
No assertion that either inverse-theorem input holds is made. -/
theorem v200_uniform_lss_to_legacy (h : V200UniformLSSInput) : V51LSSExternalInput := by
  obtain ⟨C,p,hC,h⟩ := h
  intro L inst f δ hL hδ hδ1 hf hu
  obtain ⟨w,_⟩ := h L f δ hL hδ hδ1 hf hu
  exact ⟨w⟩

end OpenAI086
