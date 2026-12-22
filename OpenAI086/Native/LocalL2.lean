import OpenAI086.Native.PairIntegral

/-! Native local positive L2 estimate with the actual V41 admissible
kernel. Square masses are Lebesgue integrals on the cell. The next step
is conversion to all a.e. measurable Lq inputs and the full exponent polytope. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

def cellSquareMass (L : V41Lattice) (I : V41Cell) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x in v41Interval L I, ‖f x‖ₑ ^ (2 : ℕ)

theorem local_L2_square_mass (L : V41Lattice) (I : V41Cell) (c0 C0 : ℝ)
    (hc : 0 < c0) (w : ℝ → ℝ → ℂ) (hw : V41Admissible L I c0 C0 w)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j)) :
    (∫⁻ z : ℝ × ℝ, ‖localIntegrand w f z‖ₑ) ≤
      ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) *
      (((cellSquareMass L I (f 0) * cellSquareMass L I (f 1)) ^ (1/2 : ℝ)) *
       ((cellSquareMass L I (f 2) * cellSquareMass L I (f 3)) ^ (1/2 : ℝ))) := by
  let F : Fin 4 → ℝ → ℝ≥0∞ := fun j =>
    (v41Interval L I).indicator (fun x => ‖f j x‖ₑ)
  let D := ENNReal.ofReal (Real.rpow (2*C0) (2*C0))
  have hF (j : Fin 4) : Measurable (F j) :=
    (hf j).enorm.indicator measurableSet_Ico
  have hmass (j : Fin 4) : (∫⁻ x : ℝ, (F j x)^2) = cellSquareMass L I (f j) := by
    have he : (fun x => (F j x)^2) =
        (v41Interval L I).indicator (fun x => ‖f j x‖ₑ ^ (2 : ℕ)) := by
      funext x
      by_cases hx : x ∈ v41Interval L I <;> simp [F, hx]
    rw [he, lintegral_indicator measurableSet_Ico]
    rfl
  have hpt (z : ℝ × ℝ) : ‖localIntegrand w f z‖ₑ ≤
      D * ∏ j : Fin 4, F j (progressionCoordinate z.1 z.2 j) := by
    by_cases hz : w z.1 z.2 = 0
    · simp [localIntegrand, hz]
    · rw [localIntegrand_enorm]
      have hp (j : Fin 4) : F j (progressionCoordinate z.1 z.2 j) =
          ‖f j (progressionCoordinate z.1 z.2 j)‖ₑ :=
        Set.indicator_of_mem (kernel_support L I c0 C0 hc w hw z.1 z.2 hz j) _
      simp_rw [hp, ← ofReal_norm]
      rw [ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (kernel_bound L I c0 C0 w hw z.1 z.2)) _
  have h := four_L2_positive F hF
  simp_rw [hmass] at h
  calc
    _ ≤ ∫⁻ z : ℝ × ℝ, D * ∏ j : Fin 4, F j (progressionCoordinate z.1 z.2 j) :=
      lintegral_mono hpt
    _ = D * ∫⁻ z : ℝ × ℝ, ∏ j : Fin 4, F j (progressionCoordinate z.1 z.2 j) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := _root_.mul_le_mul_right h D

/-- Genuine Bochner integrability for measurable inputs with finite local
square masses; no assumption on joint integrability is used. -/
theorem local_integrable_of_square_mass (L : V41Lattice) (I : V41Cell) (c0 C0 : ℝ)
    (hc : 0 < c0) (w : ℝ → ℝ → ℂ) (hw : V41Admissible L I c0 C0 w)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (hfin : ∀ j, cellSquareMass L I (f j) < ⊤) :
    Integrable (localIntegrand w f) (volume : Measure (ℝ × ℝ)) := by
  have hm : Measurable (localIntegrand w f) := by
    unfold localIntegrand
    apply (hw.1 0).continuous.measurable.mul
    exact Finset.measurable_prod _ (fun j _ => (hf j).comp (by unfold progressionCoordinate; fun_prop))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  apply (local_L2_square_mass L I c0 C0 hc w hw f hf).trans_lt
  have h0 := hfin 0
  have h1 := hfin 1
  have h2 := hfin 2
  have h3 := hfin 3
  finiteness

end OpenAI086.Native
#print axioms OpenAI086.Native.local_L2_square_mass
#print axioms OpenAI086.Native.local_integrable_of_square_mass
