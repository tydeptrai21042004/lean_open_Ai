import OpenAI086.Versioned.PaperV41LocalTargets

/-! Native interval geometry; only the project's definitions and Mathlib. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

abbrev cellMeasure (L : V41Lattice) (I : V41Cell) : Measure ℝ :=
  (ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (v41Interval L I)

theorem cell_volume (L : V41Lattice) (I : V41Cell) :
    volume (v41Interval L I) = ENNReal.ofReal (L.scale I.1) := by
  simp [v41Interval, Real.volume_Ico]

theorem cell_probability (L : V41Lattice) (I : V41Cell) :
    IsProbabilityMeasure (cellMeasure L I) := by
  constructor
  change ((ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (v41Interval L I)) Set.univ = 1
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, cell_volume, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (L.scale_pos I.1)).ne' ENNReal.ofReal_ne_top

theorem cell_memLp (L : V41Lattice) (I : V41Cell) {f : ℝ → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) : MemLp f p (cellMeasure L I) := by
  exact (hf.restrict (v41Interval L I)).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (L.scale_pos I.1)).ne')

theorem kernel_support (L : V41Lattice) (I : V41Cell) (c0 C0 : ℝ)
    (hc : 0 < c0) (w : ℝ → ℝ → ℂ) (hw : V41Admissible L I c0 C0 w)
    (x t : ℝ) (hn : w x t ≠ 0) (j : Fin 4) :
    progressionCoordinate x t j ∈ v41Interval L I := by
  have h := hw.2.1 x t hn j
  have hp := mul_pos hc (L.scale_pos I.1)
  change v41Left L I ≤ progressionCoordinate x t j ∧
    progressionCoordinate x t j < v41Left L I + L.scale I.1
  constructor <;> linarith

theorem kernel_bound (L : V41Lattice) (I : V41Cell) (c0 C0 : ℝ)
    (w : ℝ → ℝ → ℂ) (hw : V41Admissible L I c0 C0 w) (x t : ℝ) :
    ‖w x t‖ ≤ Real.rpow (2*C0) (2*C0) := by
  simpa [v41Partial, mul_comm] using hw.2.2.2 0 0 x t

end OpenAI086.Native
#print axioms OpenAI086.Native.cell_probability
#print axioms OpenAI086.Native.kernel_support
#print axioms OpenAI086.Native.kernel_bound
