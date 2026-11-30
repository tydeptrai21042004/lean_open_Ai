import OpenAI086.Versioned.PaperV52IteratedWeylSamples

/-! Lemma 4.3, p.17: integrate the pointwise modulation/translation
identity and its error. No claim of the chart-specific identity, Haar
change of variables, or Fourier-ball estimates is made here. -/
namespace OpenAI086
open MeasureTheory

/-- Exact integral perturbation with the full L1 error, not a presumed
bound on the difference of Fourier samples. -/
theorem v53_integral_modulation_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F G E : X → ℂ) (u : ℂ) (e : ℝ)
    (hG : Integrable G μ) (hE : Integrable E μ)
    (hid : ∀ x, F x = u*G x+E x)
    (he : (∫ x, ‖E x‖ ∂μ) ≤ e) :
    ‖(∫ x, F x ∂μ)-u*(∫ x, G x ∂μ)‖ ≤ e := by
  have hfun : F = fun x => u*G x+E x := funext hid
  rw [hfun, integral_add (hG.const_mul u) hE, integral_const_mul, add_sub_cancel_left]
  exact (norm_integral_le_integral_norm E).trans he

/-- Feed an actual pointwise identity into the V52 recurrence, allowing
an independent unit phase and an integrable error at each step. -/
theorem v53_integrated_sample_propagation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : ℕ → X → ℂ) (E : ℕ → X → ℂ)
    (u : ℕ → ℂ) (M : ℕ) (δ e : ℝ)
    (hδ : 0 < δ) (he : 0 ≤ e)
    (hF : ∀ j ≤ M, Integrable (F j) μ)
    (hE : ∀ j < M, Integrable (E j) μ)
    (hu : ∀ j < M, ‖u j‖ = 1)
    (hid : ∀ j < M, ∀ x, F (j+1) x = u j*F j x+E j x)
    (herror : ∀ j < M, (∫ x, ‖E j x‖ ∂μ) ≤ e)
    (hinit : 3*δ/4 ≤ ‖∫ x, F 0 x ∂μ‖)
    (hbudget : (M:ℝ)*e ≤ δ/4) :
    ∀ j ≤ M, δ/2 ≤ ‖∫ x, F j x ∂μ‖ := by
  apply v52_iterated_sample_lower_bound (fun j => ∫ x, F j x ∂μ) M δ e hδ he hinit ?_ hbudget
  intro j hj
  exact ⟨u j, hu j hj, v53_integral_modulation_error μ (F (j+1)) (F j) (E j)
    (u j) e (hF j hj.le) (hE j hj) (hid j hj) (herror j hj)⟩

end OpenAI086

namespace OpenAI086
open MeasureTheory

/-! V112: transfer an L¹ translation error through an actual Fourier
integral. The Haar translation and character covariance identities are
explicit inputs; this does not prove the chart-specific L¹ error. -/

/-- Fourier integral with a unit-modulus character. Keeping the
character abstract allows the same lemma for the paper's real coordinates. -/
noncomputable def v112FourierSample {X E : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : X → ℂ) (χ : E → X → ℂ) (ξ : E) : ℂ :=
  ∫ x, F x * χ ξ x ∂μ

/-- Unit-modulus Fourier multipliers do not enlarge the L¹ error. -/
theorem v112_fourier_error {X E : Type*} [MeasurableSpace X] (μ : Measure X)
    (F G : X → ℂ) (χ : E → X → ℂ) (ξ : E)
    (hχ : ∀ x, ‖χ ξ x‖ = 1)
    (hF : Integrable (fun x => F x*χ ξ x) μ)
    (hG : Integrable (fun x => G x*χ ξ x) μ)
    (e : ℝ) (he : (∫ x, ‖F x-G x‖ ∂μ) ≤ e) :
    ‖v112FourierSample μ F χ ξ-v112FourierSample μ G χ ξ‖ ≤ e := by
  unfold v112FourierSample
  rw [← integral_sub hF hG]
  calc
    _ ≤ ∫ x, ‖F x*χ ξ x-G x*χ ξ x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖F x-G x‖ ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by rw [← sub_mul,norm_mul,hχ x,mul_one])
    _ ≤ e := he

/-- A pointwise character-difference bound yields Fourier Lipschitz
control from the first absolute moment. This is the step before the
Fourier-ball packing argument. -/
theorem v112_fourier_lipschitz {X E : Type*} [MeasurableSpace X] [MetricSpace E]
    (μ : Measure X) (F : X → ℂ) (χ : E → X → ℂ) (w : X → ℝ)
    (hw : Integrable (fun x => ‖F x‖*w x) μ)
    (hF : ∀ ξ, Integrable (fun x => F x*χ ξ x) μ)
    (hc : ∀ ξ η x, ‖χ ξ x-χ η x‖ ≤ w x*dist ξ η)
    (D : ℝ) (hD : (∫ x, ‖F x‖*w x ∂μ) ≤ D) :
    ∀ ξ η, ‖v112FourierSample μ F χ ξ-v112FourierSample μ F χ η‖ ≤ D*dist ξ η := by
  intro ξ η
  unfold v112FourierSample
  rw [← integral_sub (hF ξ) (hF η)]
  have hf := ((hF ξ).sub (hF η)).norm
  have hg : Integrable (fun x => (‖F x‖*w x)*dist ξ η) μ := hw.mul_const _
  calc
    _ ≤ ∫ x, ‖F x*χ ξ x-F x*χ η x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (‖F x‖*w x)*dist ξ η ∂μ := by
      apply integral_mono hf hg
      intro x
      rw [← mul_sub,norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc ξ η x) (norm_nonneg _)
    _ = (∫ x, ‖F x‖*w x ∂μ)*dist ξ η := by rw [integral_mul_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right hD dist_nonneg

end OpenAI086
