import OpenAI086.Native.MainReduction
import OpenAI086.PaperProofs.PaperScaleKernel

/-! Lemma 2.4, pp. 5–6: the actual continuous scale window after spatial
summation. Write ψ = φ''' (even). The paper's kernel is
(ψ(t/A) - ψ(t/B))/t; reflecting the plus progression into the original
minus progression gives the multiplier ψ(t/B) - ψ(t/A) on its paired PV.
The scale-limit proof below uses the actual Schwartz paired kernel, not a
new finite model. Gevrey existence, the spatial tiling and the uniform
bound on the windows are separate obligations. Uncompiled candidates. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory Filter Set Topology intervalIntegral

/-- Positive scale windows [1/(n+1), n+1]. -/
def outerScaleRadius (n : ℕ) : ℝ := (n : ℝ) + 1

def outerScaleMultiplier (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ψ (t / outerScaleRadius n) - ψ (t * outerScaleRadius n)

theorem outer_scale_radius_pos (n : ℕ) : 0 < outerScaleRadius n := by
  unfold outerScaleRadius
  positivity

theorem outer_scale_radius_tendsto : Tendsto outerScaleRadius atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold outerScaleRadius
  linarith

theorem outer_scale_multiplier_even (ψ : ℝ → ℝ)
    (he : ∀ t, ψ (-t) = ψ t) (n : ℕ) (t : ℝ) :
    outerScaleMultiplier ψ n (-t) = outerScaleMultiplier ψ n t := by
  simp only [outerScaleMultiplier, neg_div, neg_mul, he]

theorem outer_scale_multiplier_bound (ψ : ℝ → ℝ) (M : ℝ)
    (hM : ∀ t, |ψ t| ≤ M) (n : ℕ) (t : ℝ) :
    |outerScaleMultiplier ψ n t| ≤ 2*M := by
  unfold outerScaleMultiplier
  have ht : |ψ (t / outerScaleRadius n) - ψ (t * outerScaleRadius n)| ≤
      |ψ (t / outerScaleRadius n)| + |ψ (t * outerScaleRadius n)| := by
    simpa [sub_eq_add_neg] using
      abs_add_le (ψ (t / outerScaleRadius n)) (-ψ (t * outerScaleRadius n))
  linarith [hM (t / outerScaleRadius n), hM (t * outerScaleRadius n)]

/-- This is the actual compact-support endpoint limit of the primitive. -/
theorem outer_scale_multiplier_tendsto (ψ : ℝ → ℝ) (R : ℝ)
    (hc : Continuous ψ) (hs : ∀ t, R < |t| → ψ t = 0)
    (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun n => outerScaleMultiplier ψ n t) atTop (𝓝 (ψ 0)) := by
  have hsmall : Tendsto (fun n => t / outerScaleRadius n) atTop (𝓝 0) := by
    have hi : Tendsto (fun n => (outerScaleRadius n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp outer_scale_radius_tendsto
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := t)).mul hi
  have hfirst : Tendsto (fun n => ψ (t / outerScaleRadius n)) atTop (𝓝 (ψ 0)) :=
    hc.continuousAt.tendsto.comp hsmall
  have hev : ∀ᶠ n : ℕ in atTop, ψ (t * outerScaleRadius n) = 0 := by
    have hp : 0 < |t| := abs_pos.mpr ht
    filter_upwards [(tendsto_atTop.1 outer_scale_radius_tendsto) (R / |t| + 1)] with n hn
    apply hs
    rw [abs_mul, abs_of_pos (outer_scale_radius_pos n)]
    have hh : R / |t| < outerScaleRadius n := by linarith
    have hm := (div_lt_iff₀ hp).mp hh
    simpa [mul_comm] using hm
  have hsecond : Tendsto (fun n => ψ (t * outerScaleRadius n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono (fun n hn => hn.symm))
  simpa [outerScaleMultiplier] using hfirst.sub hsecond

/-- Exact finite scale-window identity, with the sign in the paper. -/
theorem outer_scale_window (ψ ψ' : ℝ → ℝ) (n : ℕ) (t : ℝ) (ht : t ≠ 0)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hi : IntervalIntegrable (fun a => ψ' (t/a)/a^2) volume
      (outerScaleRadius n)⁻¹ (outerScaleRadius n)) :
    (∫ a in (outerScaleRadius n)⁻¹..outerScaleRadius n, ψ' (t/a)/a^2) =
      -(outerScaleMultiplier ψ n t)/t := by
  have hp := outer_scale_radius_pos n
  have h1 : 1 ≤ outerScaleRadius n := by unfold outerScaleRadius; positivity
  have hab : (outerScaleRadius n)⁻¹ ≤ outerScaleRadius n := by
    apply (inv_le_iff_one_le_mul₀ hp).2
    nlinarith [sq_nonneg (outerScaleRadius n - 1)]
  rw [v28_scale_window_identity ψ ψ' t _ _ ht (inv_pos.mpr hp) hab hψ hi]
  simp [outerScaleMultiplier, div_eq_mul_inv] <;> ring

/-- Measurability of the actual paired output, rather than an external
hypothesis of the final compact-testing reduction. -/
theorem outer_pv_measurable (a b c : V25S) : Measurable (v25T a b c) := by
  have hp : Measurable (fun z : ℝ × ℝ => v25Pair a b c z.1 z.2) := by
    unfold v25Pair pairedHilbertKernel symmetricTripleNumerator
    fun_prop
  unfold v25T
  exact measurable_const.mul hp.integral_prod_right'

/-- Reflection of the plus progression in the manuscript gives exactly
one copy of the paired minus kernel. The raw window is required to be
integrable; this is later discharged using smooth cutoff derivatives. -/
theorem outer_raw_window_pair (ψ : ℝ → ℝ) (he : ∀ t, ψ (-t) = ψ t)
    (n : ℕ) (a b c : V25S) (x : ℝ)
    (hi : Integrable (fun t => -(outerScaleMultiplier ψ n t : ℂ) *
      kernelPlus (fun i => (![a,b,c] : Fin 3 → V25S) i) x t)) :
    (∫ t, -(outerScaleMultiplier ψ n t : ℂ) *
      kernelPlus (fun i => (![a,b,c] : Fin 3 → V25S) i) x t) =
      (2 : ℂ)⁻¹ * ∫ t, (outerScaleMultiplier ψ n t : ℂ) * v25Pair a b c x t := by
  let f : Fin 3 → ℝ → ℂ := fun i => (![a,b,c] : Fin 3 → V25S) i
  let K : ℝ → ℂ := fun t => -(outerScaleMultiplier ψ n t : ℂ) * kernelPlus f x t
  have hk : Integrable K := hi
  have hsum : (fun t => K t + K (-t)) =
      fun t => (outerScaleMultiplier ψ n t : ℂ) * v25Pair a b c x t := by
    funext t
    change -(outerScaleMultiplier ψ n t : ℂ) * kernelPlus f x t +
      -(outerScaleMultiplier ψ n (-t) : ℂ) * kernelPlus f x (-t) = _
    have h₁ : kernelPlus f x t = -kernelMinus f x (-t) := by
      rw [kernel_reversal, neg_neg]
    have h₂ : kernelPlus f x (-t) = -kernelMinus f x t := by
      have h := kernel_reversal f x (-t)
      rw [neg_neg] at h
      rw [h, neg_neg]
    rw [outer_scale_multiplier_even ψ he n t, h₁, h₂]
    change _ = (outerScaleMultiplier ψ n t : ℂ) * pairedHilbertKernel f x t
    rw [← symmetric_kernel_pair f x t]
    ring
  change (∫ t, K t) = _
  rw [← hsum, integral_add hk hk.comp_neg, integral_neg_eq_self K volume]
  ring

/-- The symmetrized actual four-linear scale-window integral on R². -/
def outerPairedWindow (ψ : ℝ → ℝ) (n : ℕ) (f : ℝ → ℂ)
    (a b c : V25S) : ℂ :=
  (2 : ℂ)⁻¹ * ∫ z : ℝ × ℝ,
    (outerScaleMultiplier ψ n z.2 : ℂ) * (f z.1 * v25Pair a b c z.1 z.2)
    ∂((volume : Measure ℝ).prod volume)

theorem outer_test_pair_integrable (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : V25S) :
    Integrable (fun z : ℝ × ℝ => f z.1 * v25Pair a b c z.1 z.2)
      ((volume : Measure ℝ).prod volume) := by
  have hi : Integrable (fun z : ℝ × ℝ => v25Pair a b c z.1 z.2)
      ((volume : Measure ℝ).prod volume) := v25_joint_integrable (![a,b,c])
  have hm : Measurable (fun z : ℝ × ℝ => v25Pair a b c z.1 z.2) := by
    unfold v25Pair pairedHilbertKernel symmetricTripleNumerator
    fun_prop
  apply hi.norm.mono' ((hf.comp measurable_fst).mul hm).aestronglyMeasurable
  filter_upwards [] with z
  rw [norm_mul]
  calc
    _ ≤ 1 * ‖v25Pair a b c z.1 z.2‖ := mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
    _ = _ := one_mul _

/-- Dominated convergence in the original continuous spatial and scale
variables after pairing. No bound in L³ is used to justify this limit. -/
theorem outer_paired_window_tendsto (ψ : ℝ → ℝ) (R M : ℝ)
    (hc : Continuous ψ) (hs : ∀ t, R < |t| → ψ t = 0)
    (hM : ∀ t, |ψ t| ≤ M) (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : V25S) :
    Tendsto (fun n => outerPairedWindow ψ n f a b c) atTop
      (𝓝 ((ψ 0 : ℂ) * ∫ x, f x * v25T a b c x)) := by
  let μ := (volume : Measure ℝ).prod volume
  let G : ℝ × ℝ → ℂ := fun z => f z.1 * v25Pair a b c z.1 z.2
  have hG : Integrable G μ := outer_test_pair_integrable f hf hb a b c
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hlim : Tendsto (fun n => ∫ z, (outerScaleMultiplier ψ n z.2 : ℂ) * G z ∂μ)
      atTop (𝓝 (∫ z, (ψ 0 : ℂ) * G z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => (2*M)*‖G z‖)
    · intro n
      have hm : Measurable (fun z : ℝ × ℝ => (outerScaleMultiplier ψ n z.2 : ℂ)) := by
        unfold outerScaleMultiplier
        fun_prop
      exact hm.aestronglyMeasurable.mul hG.aestronglyMeasurable
    · exact hG.norm.const_mul _
    · intro n
      filter_upwards [] with z
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (outer_scale_multiplier_bound ψ M hM n z.2) (norm_nonneg _)
    · filter_upwards [] with z
      by_cases ht : z.2 = 0
      · have hz : G z = 0 := by simp [G, v25Pair, ht, pairedHilbertKernel_zero]
        simp [hz]
      · have h := outer_scale_multiplier_tendsto ψ R hc hs z.2 ht
        have hc' : Tendsto (fun n => (outerScaleMultiplier ψ n z.2 : ℂ)) atTop
            (𝓝 (ψ 0 : ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp h
        exact hc'.mul tendsto_const_nhds
  have he : (2 : ℂ)⁻¹ * (∫ z, (ψ 0 : ℂ) * G z ∂μ) =
      (ψ 0 : ℂ) * ∫ x, f x * v25T a b c x := by
    rw [integral_const_mul, integral_prod _ hG]
    simp only [G, v25T, integral_const_mul]
    rw [show (fun x => f x * ((2 : ℂ)⁻¹ * ∫ t, v25Pair a b c x t)) =
      fun x => (2 : ℂ)⁻¹ * (f x * ∫ t, v25Pair a b c x t) from by
        funext x; ring, integral_const_mul]
    ring
  rw [← he]
  exact (tendsto_const_nhds (x := (2 : ℂ)⁻¹)).mul hlim

/-- If the actual windows have the uniform bound furnished by the
local estimate and maximal theorem, their limit gives compact testing.
The premise is the precise remaining scale-window estimate, not a claim
that it has already been deduced from Theorem 2.2. -/
theorem outer_compact_tests_of_windows (ψ : ℝ → ℝ) (R M C : ℝ)
    (hc : Continuous ψ) (hs : ∀ t, R < |t| → ψ t = 0)
    (hM : ∀ t, |ψ t| ≤ M) (hψ0 : ψ 0 ≠ 0) (hC : 0 ≤ C)
    (hw : ∀ (a b c : V24Schwartz) (f : ℝ → ℂ), Measurable f →
      (∀ x, ‖f x‖ ≤ 1) →
      (∃ k : ℕ, ∀ x ∉ Icc (-(k : ℝ)) (k : ℝ), f x = 0) →
      ∀ n, ‖outerPairedWindow ψ n f a b c‖ ≤ C *
        ‖v24SchwartzEmbedding a‖ * ‖v24SchwartzEmbedding b‖ * ‖v24SchwartzEmbedding c‖) :
    CompactTestingBound := by
  refine ⟨C / |ψ 0|, div_nonneg hC (abs_nonneg _), ?_⟩
  intro a b c f hf hb hk
  have ht := (outer_paired_window_tendsto ψ R M hc hs hM f hf hb a b c).norm
  have h := le_of_tendsto ht (Filter.Eventually.of_forall (hw a b c f hf hb hk))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  have hp := abs_pos.mpr hψ0
  calc
    ‖∫ x, f x * v25T a b c x‖ ≤
        (C * ‖v24SchwartzEmbedding a‖ * ‖v24SchwartzEmbedding b‖ *
          ‖v24SchwartzEmbedding c‖) / |ψ 0| := by
      apply (le_div_iff₀ hp).2
      simpa [mul_comm] using h
    _ = _ := by ring

/-- The final extension now follows from the same window bound, without
an additional measurability premise. -/
theorem outer_full_main_of_compact_tests (h : CompactTestingBound) : V41FullMainGoal :=
  full_main_of_compact_tests h outer_pv_measurable

end OpenAI086.Native
#print axioms OpenAI086.Native.outer_scale_window
#print axioms OpenAI086.Native.outer_paired_window_tendsto
#print axioms OpenAI086.Native.outer_compact_tests_of_windows
#print axioms OpenAI086.Native.outer_full_main_of_compact_tests
