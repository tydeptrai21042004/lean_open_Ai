import OpenAI086.PaperTargets.ExactStatements

/-! Lemma 3.2 in the full ambient private-coordinate space, on the actual
normalized cell. Only the active count is bounded by D. -/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators ENNReal

def V23830Lemma32Goal : Prop :=
  ∀ (L : V41Lattice) (I : V41Cell) (n : ℕ) (A : Finset (Fin n))
    (φ : ℝ → Fin n → ℂ) (a : Fin n → ℝ) (D : ℝ) (hD : 0 < D),
    (∀ i, 1 / D ≤ a i) → (A.card : ℝ) ≤ D →
    ∀ (hm : ∀ i ∈ A, AEStronglyMeasurable (v44PrivateColumn φ a i) (Native.cellMeasure L I))
      (hb : ∀ᵐ x ∂Native.cellMeasure L I, ∀ i ∈ A, ‖v44PrivateColumn φ a i x‖ ≤ D),
    let μ := Native.cellMeasure L I
    letI : IsProbabilityMeasure μ := Native.cell_probability L I
    let Φ := v44L2Columns μ (v230MaskedColumn A φ a)
      (v230_masked_memLp μ A φ a D hD hm hb)
    (∀ c : Fin n → ℂ, ∀ᵐ x ∂μ,
      v42L2Norm (v230SupportedCoeff A c) / D ≤ ‖∑ i, c i • v230MaskedColumn A φ a i x‖ ∧
      ‖∑ i, c i • v230MaskedColumn A φ a i x‖ ≤ D*Real.sqrt D*v42L2Norm (v230SupportedCoeff A c)) ∧
    (∀ z : Lp (V44Value n) 2 μ,
      (∃! c : Fin n → ℂ, (∀ i ∉ A, c i = 0) ∧ (∑ i, c i • Φ i) = v44Projection Φ z) ∧
      (∀ᵐ x ∂μ, ‖v44Projection Φ z x‖ ≤ D^5*(∫ y, ‖z y‖ ∂μ))) ∧
    (∀ (f : ℝ → ℂ) (hf : MemLp (fun x => v45ScalarValue (n := n) (f x)) 2 μ),
      let z := hf.toLp (fun x => v45ScalarValue (n := n) (f x))
      ∃ c : Fin n → ℂ, (∀ i ∉ A, c i = 0) ∧ (∑ i, c i • Φ i) = v44Projection Φ z ∧
        ∀ i ∈ A, (∫ x, (f x - (v44Projection Φ z x).ofLp 0) * star (φ x i) ∂μ) = (a i : ℂ)^2*c i)

theorem v23830_lemma32_candidate : V23830Lemma32Goal := by
  intro L I n A φ a D hD ha hc hm hb
  let μ := Native.cellMeasure L I
  letI : IsProbabilityMeasure μ := Native.cell_probability L I
  dsimp only
  have hnonzero : ∀ i, a i ≠ 0 := fun i => ((one_div_pos.mpr hD).trans_le (ha i)).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro c
    filter_upwards [hb] with x hx
    simpa only [v230SupportedCoeff] using v230_masked_synthesis A φ a D hD ha hc x hx c
  · intro z
    exact ⟨v230_masked_refit_unique μ A φ a hnonzero (v230_masked_memLp μ A φ a D hD hm hb) z,
      v230_masked_projection_bound μ A φ a D hD ha hc hm hb z⟩
  · intro f hf
    exact v230_masked_scalar_moment μ A φ a hnonzero (v230_masked_memLp μ A φ a D hD hm hb) f hf

end OpenAI086
#print axioms OpenAI086.v23830_lemma32_candidate
