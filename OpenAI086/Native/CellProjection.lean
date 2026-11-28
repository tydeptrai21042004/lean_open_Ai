import OpenAI086.Native.CellMeasure
import OpenAI086.Versioned.PaperV56Lemma32

/-! Section 3, Lemma 3.2: instantiate the independent private-coordinate
projection on the exact Section 2 normalized cell measure. Essential
column bounds and measurability are the original local hypotheses. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

theorem cell_column_memLp (L : V41Lattice) (I : V41Cell) {n : ℕ}
    (φ : ℝ → Fin n → ℂ) (a : Fin n → ℝ) (D : ℝ) (hD : 0 < D)
    (hm : ∀ i, AEStronglyMeasurable (v44PrivateColumn φ a i) (cellMeasure L I))
    (hb : ∀ᵐ x ∂cellMeasure L I, ∀ i, ‖φ x i‖^2 + (a i)^2 ≤ D^2) :
    ∀ i, MemLp (v44PrivateColumn φ a i) 2 (cellMeasure L I) := by
  let : IsProbabilityMeasure (cellMeasure L I) := cell_probability L I
  exact v56_private_column_memLp (cellMeasure L I) φ a D hD hm hb

/-- The normalized private-coordinate projection and moment lemma on an
actual V41 cell. In particular no L¹-integrability assumption on the
L² input, or separate L² column-membership assumption, is necessary. -/
theorem paper_cell_lemma32 (L : V41Lattice) (I : V41Cell) {n : ℕ}
    (φ : ℝ → Fin n → ℂ) (a : Fin n → ℝ) (D : ℝ) (hD : 0 < D)
    (hn : (n : ℝ) ≤ D) (ha : ∀ i, 1 / D ≤ a i)
    (hm : ∀ i, AEStronglyMeasurable (v44PrivateColumn φ a i) (cellMeasure L I))
    (hb : ∀ᵐ x ∂cellMeasure L I, ∀ i, ‖φ x i‖^2 + (a i)^2 ≤ D^2) :
    let μ := cellMeasure L I
    let Φ := v44L2Columns μ (v44PrivateColumn φ a)
      (cell_column_memLp L I φ a D hD hm hb)
    (∀ c : Fin n → ℂ, ∀ᵐ x ∂μ,
      v42L2Norm c / D ≤ ‖∑ i, c i • v44PrivateColumn φ a i x‖ ∧
      ‖∑ i, c i • v44PrivateColumn φ a i x‖ ≤ D * Real.sqrt D * v42L2Norm c) ∧
    (∀ z : Lp (V44Value n) 2 μ,
      (∃! c : Fin n → ℂ, (∑ i, c i • Φ i) = v44Projection Φ z) ∧
      (∀ᵐ x ∂μ, ‖v44Projection Φ z x‖ ≤ D^5 * (∫ y, ‖z y‖ ∂μ))) ∧
    (∀ (f : ℝ → ℂ) (hf : MemLp (fun x => v45ScalarValue (n := n) (f x)) 2 μ),
      let z := hf.toLp (fun x => v45ScalarValue (n := n) (f x))
      ∃ c : Fin n → ℂ, (∑ i, c i • Φ i) = v44Projection Φ z ∧
        ∀ i, (∫ x, (f x - (v44Projection Φ z x).ofLp 0) * star (φ x i) ∂μ) =
          (a i : ℂ)^2 * c i) := by
  let : IsProbabilityMeasure (cellMeasure L I) := cell_probability L I
  exact v56_lemma32 (cellMeasure L I) φ a D hD hn ha hm hb

end OpenAI086.Native
#print axioms OpenAI086.Native.cell_column_memLp
#print axioms OpenAI086.Native.paper_cell_lemma32
