import OpenAI086.Native.OuterKernelCells

/-! Lemma 2.4, p. 5: cancellation for the actual scaled kernels assigned
in OuterKernelCells. We differentiate the scaled directional primitive,
then integrate over an interval containing the support. This avoids an
unproved change-of-variable assertion for totalized integrals.
Uncompiled candidates. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory Set intervalIntegral

/-- Derivative of the scaled primitive, with all scale factors accounted
for: (D*a) times a primitive of W(t/a) differentiates to D*W(t/a). -/
theorem outer_rescaled_primitive_derivative (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (D a : ℝ) (ha : 0 < a) (m : ℤ) (u s : ℝ) (j : Fin 4) :
    HasDerivAt (fun t => D*a*outerKernelPrimitive ω φ j
      (u/a-(m : ℝ)-(j.val : ℝ)*(t/a)) (t/a))
      (D*outerKernel ω φ ((u-(j.val : ℝ)*s)/a-(m : ℝ)) (s/a)) s := by
  have hline : HasDerivAt (fun t : ℝ => t/a) a⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const a⁻¹
  have h := ((outer_directional_derivative ω φ hω hφ (u/a-(m : ℝ)) (s/a) j).comp s hline).const_mul (D*a)
  have he : u/a-(m : ℝ)-(j.val : ℝ)*(s/a) = (u-(j.val : ℝ)*s)/a-(m : ℝ) := by
    ring
  convert h using 1 <;> simp only [Function.comp_def, he] <;> field_simp [ha.ne'] <;> ring

/-- Cancellation and actual integrability of every scaled marginal. -/
theorem outer_rescaled_marginal (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (D a R : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hs : ∀ k t, R ≤ |t| → φ k t = 0) (m : ℤ) (u : ℝ) (j : Fin 4) :
    Integrable (fun t => D*outerKernel ω φ ((u-(j.val : ℝ)*t)/a-(m : ℝ)) (t/a)) ∧
    (∫ t, D*outerKernel ω φ ((u-(j.val : ℝ)*t)/a-(m : ℝ)) (t/a)) = 0 := by
  let B := a*R
  let F : ℝ → ℝ := fun t => D*outerKernel ω φ ((u-(j.val : ℝ)*t)/a-(m : ℝ)) (t/a)
  have hB : 0 < B := mul_pos ha hR
  have hcω (k : ℕ) : Continuous (ω k) := continuous_iff_continuousAt.mpr
    (fun x => (hω k x).continuousAt)
  have hcφ (k : ℕ) : Continuous (φ k) := continuous_iff_continuousAt.mpr
    (fun x => (hφ k x).continuousAt)
  have hc : Continuous F := by
    unfold F outerKernel
    fun_prop
  have htail (t : ℝ) (ht : B ≤ |t|) (k : ℕ) : φ k (t/a) = 0 := by
    apply hs
    rw [abs_div,abs_of_pos ha]
    apply (le_div_iff₀ ha).mpr
    simpa [B,mul_comm] using ht
  have hzero : ∀ t ∉ Ioc (-B) B, F t = 0 := by
    intro t ht
    have hh : B ≤ |t| := by
      by_contra! h
      exact ht ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
    have hz (k : ℕ) := htail t hh k
    simp [F,outerKernel,hz]
  have hI : IntegrableOn F (Ioc (-B) B) := (hc.intervalIntegrable (-B) B).1
  have hind : (Ioc (-B) B).indicator F = F := by
    funext t
    by_cases ht : t ∈ Ioc (-B) B
    · exact indicator_of_mem ht _
    · rw [indicator_of_not_mem ht,hzero t ht]
  constructor
  · change Integrable F
    rw [← hind]
    exact hI.integrable_indicator measurableSet_Ioc
  · change (∫ t, F t) = 0
    rw [← hind,integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (show -B ≤ B by linarith)]
    rw [integral_eq_sub_of_hasDerivAt
      (fun t _ => outer_rescaled_primitive_derivative ω φ hω hφ D a ha m u t j)
      (hc.intervalIntegrable (-B) B)]
    have hz1 (k : ℕ) := htail B (by simp [abs_of_pos hB]) k
    have hz2 (k : ℕ) := htail (-B) (by simp [abs_of_pos hB]) k
    fin_cases j <;> simp [outerKernelPrimitive,hz1,hz2]

/-- Admissibility condition (2) for the actual translated and scaled W. -/
theorem outer_rescaled_zero_marginals (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (D a R : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hs : ∀ k t, R ≤ |t| → φ k t = 0) (m : ℤ) :
    HasZeroProgressionMarginals (outerRescaledKernel ω φ D a m) := by
  intro u j
  obtain ⟨hi,hz⟩ := outer_rescaled_marginal ω φ hω hφ D a R ha hR hs m u j
  refine ⟨?_,?_⟩
  · simpa only [outerRescaledKernel] using hi.ofReal
  · simp only [outerRescaledKernel]
    rw [integral_complex_ofReal,hz]
    simp

end OpenAI086.Native
#print axioms OpenAI086.Native.outer_rescaled_zero_marginals
