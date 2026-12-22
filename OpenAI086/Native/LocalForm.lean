import OpenAI086.Native.CellMeasure

/-! Original complex local form. The Fubini and norm steps do not use the
reference interpolation theorem. Integrability is supplied explicitly. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

def localIntegrand (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (z : ℝ × ℝ) : ℂ :=
  w z.1 z.2 * ∏ j : Fin 4, f j (progressionCoordinate z.1 z.2 j)

theorem localIntegrand_enorm (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (z : ℝ × ℝ) : ‖localIntegrand w f z‖ₑ =
      ENNReal.ofReal (‖w z.1 z.2‖ * ∏ j : Fin 4,
        ‖f j (progressionCoordinate z.1 z.2 j)‖) := by
  rw [← ofReal_norm]
  simp only [localIntegrand, norm_mul, norm_prod]

/-- Fubini for the original iterated integral, with its exact complex scale. -/
theorem local_fubini (r : ℝ) (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hi : Integrable (localIntegrand w f) (volume : Measure (ℝ × ℝ))) :
    fourLinearLocalForm r w f = (r : ℂ)⁻¹ ^ 2 *
      ∫ z : ℝ × ℝ, localIntegrand w f z := by
  unfold fourLinearLocalForm
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi] <;> rfl

theorem local_form_le_absolute (r : ℝ) (hr : 0 < r)
    (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hi : Integrable (localIntegrand w f) (volume : Measure (ℝ × ℝ))) :
    ENNReal.ofReal ‖fourLinearLocalForm r w f‖ ≤ v41AbsoluteLocalForm r w f := by
  have hscale : ‖(r : ℂ)⁻¹ ^ 2‖ₑ = (ENNReal.ofReal r)⁻¹ ^ 2 := by
    simp only [← ofReal_norm, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hr.le), ENNReal.ofReal_inv_of_pos hr]
  rw [ofReal_norm, local_fubini r w f hi, enorm_mul, hscale]
  unfold v41AbsoluteLocalForm
  apply _root_.mul_le_mul_right
  simpa only [localIntegrand_enorm] using
    (enorm_integral_le_lintegral_enorm (localIntegrand w f))

/-- Pointwise truncation to the actual cell leaves every admissible
integrand unchanged, by interior support (not just an abstract locality assumption). -/
theorem local_integrand_restrict (L : V41Lattice) (I : V41Cell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : V41Admissible L I c0 C0 w) (f : Fin 4 → ℝ → ℂ) (z : ℝ × ℝ) :
    localIntegrand w (fun j => (v41Interval L I).indicator (f j)) z =
      localIntegrand w f z := by
  by_cases hz : w z.1 z.2 = 0
  · simp [localIntegrand, hz]
  · unfold localIntegrand
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact Set.indicator_of_mem (kernel_support L I c0 C0 hc w hw z.1 z.2 hz j) _

/-- Exact simultaneous scaling of the four inputs, before using any stopping estimate. -/
theorem local_form_scale (r : ℝ) (w : ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (a : Fin 4 → ℂ) :
    fourLinearLocalForm r w (fun j x => a j * f j x) =
      (∏ j, a j) * fourLinearLocalForm r w f := by
  unfold fourLinearLocalForm
  have he (x t : ℝ) : w x t * ∏ j : Fin 4, a j * f j (progressionCoordinate x t j) =
      (∏ j : Fin 4, a j) * (w x t * ∏ j : Fin 4, f j (progressionCoordinate x t j)) := by
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [he, integral_const_mul]
  ring

end OpenAI086.Native
#print axioms OpenAI086.Native.local_fubini
#print axioms OpenAI086.Native.local_form_le_absolute
#print axioms OpenAI086.Native.local_integrand_restrict
#print axioms OpenAI086.Native.local_form_scale
