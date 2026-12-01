import OpenAI086.Versioned.PaperV53WeylIntegral
import OpenAI086.PaperProofs.PaperWeylSubspace

/-! V113 candidate: connect the L¹ translation error to the Fourier
packing obstruction in Lemma 4.3 (pp. 16–17). The chart-specific L¹
bound, character laws, Haar covariance and Plancherel remain inputs.
No bound on the horizontal oscillation is imposed. -/
namespace OpenAI086
open MeasureTheory

/-- A one-step Fourier recurrence obtained from the same physical
translation error at every frequency. The two covariance equations
are exact integrals, not assumed Fourier sample inequalities. -/
theorem v113_fourier_recurrence {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] (μ : Measure X) (F G : X → ℂ)
    (χ : E → X → ℂ) (ξ ω : E) (u a : ℂ) (e : ℝ)
    (hu : ‖u‖ = 1) (ha : ‖a‖ = 1)
    (hχ : ∀ x, ‖χ ξ x‖ = 1)
    (hG : Integrable (fun x => G x * χ ξ x) μ)
    (hleft : v112FourierSample μ G χ ξ = u * v112FourierSample μ F χ (ξ-ω))
    (H : X → ℂ) (hH : Integrable (fun x => H x * χ ξ x) μ)
    (hright : v112FourierSample μ H χ ξ = a * v112FourierSample μ F χ ξ)
    (herr : (∫ x, ‖G x-H x‖ ∂μ) ≤ e) :
    ∃ b : ℂ, ‖b‖ = 1 ∧
      ‖v112FourierSample μ F χ (ξ-ω)-b*v112FourierSample μ F χ ξ‖ ≤ e := by
  have he := v112_fourier_error μ G H χ ξ hχ hG hH e herr
  rw [hleft,hright] at he
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  refine ⟨u⁻¹*a, ?_, ?_⟩
  · rw [norm_mul, norm_inv, hu, ha] <;> norm_num
  · have hid : u * (v112FourierSample μ F χ (ξ-ω) -
        (u⁻¹*a)*v112FourierSample μ F χ ξ) =
        u*v112FourierSample μ F χ (ξ-ω)-a*v112FourierSample μ F χ ξ := by
      rw [mul_sub, ← mul_assoc u (u⁻¹*a), ← mul_assoc u u⁻¹, mul_inv_cancel₀ hu0, one_mul]
    rw [← hid, norm_mul, hu, one_mul] at he
    exact he

/-- Scalar cutoff product error. The phase factor has modulus one;
its difference from one is controlled by the bounded residual phase. -/
theorem v113_cutoff_product_error (a b a' b' p : ℂ)
    (A B da db dp : ℝ) (ha : ‖a‖ ≤ A) (hb' : ‖b'‖ ≤ B)
    (hb : ‖b‖ ≤ B) (hp : ‖p‖ = 1)
    (hda : ‖a'-a‖ ≤ da) (hdb : ‖b'-b‖ ≤ db)
    (hdp : ‖p-1‖ ≤ dp) :
    ‖a'*b'*p-a*b‖ ≤ da*B+A*db+A*B*dp := by
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  have hB : 0 ≤ B := (norm_nonneg _).trans hb
  have hda0 : 0 ≤ da := (norm_nonneg _).trans hda
  have hdb0 : 0 ≤ db := (norm_nonneg _).trans hdb
  have hdp0 : 0 ≤ dp := (norm_nonneg _).trans hdp
  have hid : a'*b'*p-a*b = ((a'-a)*b'*p+a*(b'-b)*p)+a*b*(p-1) := by ring
  rw [hid]
  calc
    _ ≤ ‖(a'-a)*b'*p+a*(b'-b)*p‖+‖a*b*(p-1)‖ := norm_add_le _ _
    _ ≤ (‖(a'-a)*b'*p‖+‖a*(b'-b)*p‖)+‖a*b*(p-1)‖ :=
      add_le_add_right (norm_add_le _ _) _
    _ ≤ da*B+A*db+A*B*dp := by
      simp only [norm_mul, hp, mul_one]
      exact add_le_add (add_le_add
        (mul_le_mul hda hb' (norm_nonneg _) hda0)
        (mul_le_mul ha hdb (norm_nonneg _) hA))
        (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hA) hdp
          (norm_nonneg _) (mul_nonneg hA hB))

/-- Finite chart summation with a common pointwise error bound.
The cardinality is the local overlap, not a frequency magnitude. -/
theorem v113_sum_chart_errors {ι : Type*} (s : Finset ι)
    (a b : ι → ℂ) (ε : ℝ) (h : ∀ i ∈ s, ‖a i-b i‖ ≤ ε) :
    ‖(∑ i ∈ s, a i)-(∑ i ∈ s, b i)‖ ≤ (s.card:ℝ)*ε := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ‖a i-b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, ε := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

/-- Choose enough Fourier balls to contradict a finite energy bound.
This eliminates a free sample-count premise in the packing argument. -/
theorem v113_choose_sample_count (δ v energy : ℝ)
    (hδ : 0 < δ) (hv : 0 < v) :
    ∃ M : ℕ, 0 < M ∧ energy < (M:ℝ)*((δ/3)^2*v) := by
  have hc : 0 < (δ/3)^2*v := by positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (max 0 (energy/((δ/3)^2*v)))
  refine ⟨M, ?_, ?_⟩
  · have h : (0:ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
    exact_mod_cast h
  · exact (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hM)

/-- Modulating the physical input shifts the Fourier frequency. The
character identity is a pointwise algebraic law, not an integral premise. -/
theorem v113_modulation_covariance {X E : Type*} [MeasurableSpace X]
    [AddCommGroup E] (μ : Measure X) (F : X → ℂ)
    (χ : E → X → ℂ) (m : X → ℂ) (ξ ω : E) (u : ℂ)
    (hc : ∀ x, m x * χ ξ x = χ (ξ-ω) x) :
    v112FourierSample μ (fun x => u*m x*F x) χ ξ =
      u*v112FourierSample μ F χ (ξ-ω) := by
  unfold v112FourierSample
  have hid : (fun x => u*m x*F x*χ ξ x) =
      (fun x => u*(F x*χ (ξ-ω) x)) := by
    funext x
    calc
      _ = u*(F x*(m x*χ ξ x)) := by ring
      _ = _ := by rw [hc x]
  rw [hid, integral_const_mul]

/-- Convert the uniform chart error on its fixed support into the L¹
error used by the Fourier argument. The indicator is integrable because
in the intended application the support is a fixed finite-volume box. -/
theorem v113_supported_error_L1 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (E : X → ℂ) (b : ℝ)
    (hb : 0 ≤ b) (hS : MeasurableSet S) (hE : Integrable E μ)
    (hconst : Integrable (S.indicator (fun _ : X => b)) μ)
    (hout : ∀ x ∉ S, E x = 0) (hin : ∀ x ∈ S, ‖E x‖ ≤ b) :
    (∫ x, ‖E x‖ ∂μ) ≤ b*(μ S).toReal := by
  have hmono : ∀ x, ‖E x‖ ≤ S.indicator (fun _ : X => b) x := by
    intro x
    by_cases hx : x ∈ S
    · simpa [Set.indicator_of_mem hx] using hin x hx
    · simp [Set.indicator_of_notMem hx, hout x hx]
  calc
    _ ≤ ∫ x, S.indicator (fun _ : X => b) x ∂μ :=
      integral_mono hE.norm hconst hmono
    _ = _ := by
      rw [integral_indicator hS, integral_const]
      simp [Measure.real, smul_eq_mul, mul_comm]

/-- The paper's explicit choice of ball radius gives both needed
smallness inequalities without any dependence on the spatial frequencies. -/
theorem v113_radius_bounds (δ D : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hD : 1 ≤ D) :
    let ρ := δ/(100*D)
    0 < ρ ∧ 2*ρ < 1 ∧ D*ρ ≤ δ/6 := by
  dsimp
  have hden : 0 < 100*D := by linarith
  refine ⟨div_pos hδ hden, ?_, ?_⟩
  · have hh : δ/(100*D) < (1:ℝ)/2 := (div_lt_iff₀ hden).2 (by nlinarith)
    linarith
  · have he : D*(δ/(100*D)) = δ/100 := by
      field_simp [show D ≠ 0 by linarith] <;> ring
    rw [he]
    linarith

end OpenAI086
