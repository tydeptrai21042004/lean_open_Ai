import OpenAI086.Manuscript.Lemma48L2
import OpenAI086.Manuscript.Lemma410
import OpenAI086.Manuscript.Lemma410Dual

/-!
# Lemma 4.10 on `L²` (p. 26)

The abstract decomposition (`Decomposition.decomposition`) applied to `E = Lp ℂ 2 μ`, whose real
inner product is Mathlib's `⟪f, g⟫ = ∫ Re(g · conj f)`, with the seminorms
`NU = ‖·‖_U` and `N1 = ‖·‖₁` of `Lemma48L2.lean`.

* `dual_from_L2` — the abstract condition `⟪v, h⟫ ≤ 1` on the `N1`-ball of radius `σ` gives the
  function-level condition `Re ∫ conj(v) h ≤ 1` for bounded measurable `v` with `∫|v| ≤ σ`.
* `decomposition_L2` — **Lemma 4.10**: if Lemma 4.9 holds in the form
  "`‖g‖_∞ ≤ 1` and `‖g‖_U > σ²` give an atom `φ ∈ A` with `|⟪g, φ⟫| ≥ κ`", then with
  `M ≥ 2σ/κ` every `f` with `‖f‖₂ ≤ 1` is `s + u + v` with `s` a combination of atoms of total
  coefficient at most `M`, `‖u‖_U ≤ σ`, `‖v‖₁ ≤ 2σ`.

The supremum bound for `σ h` comes from `ae_norm_le_of_dual`, as on p. 26.
-/

namespace OpenAI086.Manuscript.Decomposition

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
  [μ.IsNegInvariant]

/-- From the abstract `L¹`-ball condition to the function-level one. -/
theorem dual_from_L2 (h : Lp ℂ 2 μ) {σ : ℝ}
    (hv : ∀ v : Lp ℂ 2 μ, Cube.N1 μ v ≤ σ → inner ℝ v h ≤ 1) :
    ∀ v : G → ℂ, Measurable v → (∃ C, ∀ x, ‖v x‖ ≤ C) → ∫ x, ‖v x‖ ∂μ ≤ σ →
      (∫ x, conj (v x) * h x ∂μ).re ≤ 1 := by
  intro v hvm ⟨C, hC⟩ hint
  have hmem : MemLp v 2 μ := MemLp.of_bound hvm.aestronglyMeasurable C (ae_of_all _ hC)
  set V : Lp ℂ 2 μ := hmem.toLp v with hVdef
  have hV : (V : G → ℂ) =ᵐ[μ] v := MemLp.coeFn_toLp hmem
  have hN1 : Cube.N1 μ V ≤ σ := by
    show (eLpNorm (V : G → ℂ) 1 μ).toReal ≤ σ
    rw [eLpNorm_congr_ae hV, eLpNorm_one_eq_lintegral_enorm hvm.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_enorm hvm.aestronglyMeasurable]
    exact hint
  have hin := hv V hN1
  have hh := Cube.lp_measurable μ h
  have hL1 : Integrable (h : G → ℂ) μ := (Lp.memLp h).integrable one_le_two
  have hInt : Integrable (fun x => conj (v x) * h x) μ := by
    refine Integrable.mono' (hL1.norm.const_mul C)
      ((Complex.continuous_conj.measurable.comp hvm).mul hh).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    show ‖conj (v x) * h x‖ ≤ C * ‖h x‖
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have e : inner ℝ V h = (∫ x, conj (v x) * h x ∂μ).re := by
    rw [MeasureTheory.L2.inner_def]
    calc ∫ a, inner ℝ ((V : G → ℂ) a) ((h : G → ℂ) a) ∂μ
        = ∫ a, (conj (v a) * h a).re ∂μ :=
          integral_congr_ae (hV.mono fun a ha => by
            show inner ℝ ((V : G → ℂ) a) ((h : G → ℂ) a) = (conj (v a) * h a).re
            rw [Complex.inner, ha, mul_comm])
      _ = (∫ a, conj (v a) * h a ∂μ).re := by
          have h1 := integral_re (𝕜 := ℂ) hInt
          simp only [RCLike.re_to_complex] at h1
          exact h1
  rw [e] at hin
  exact hin

/-- **Lemma 4.10 on `L²(I)`.** -/
theorem decomposition_L2 (A : Set (Lp ℂ 2 μ)) {σ κ M : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hM0 : 0 < M) (hM : 2 * σ / κ ≤ M)
    (h49 : ∀ g : Lp ℂ 2 μ, (∀ᵐ x ∂μ, ‖(g : G → ℂ) x‖ ≤ 1) → σ ^ 2 < Cube.NU μ g →
      ∃ φ ∈ A, κ ≤ |inner ℝ g φ|)
    (f : Lp ℂ 2 μ) (hf : ‖f‖ ≤ 1) :
    ∃ s ∈ convexHull ℝ (M • (A ∪ -A) ∪ {0}), ∃ u v : Lp ℂ 2 μ,
      f = s + u + v ∧ Cube.NU μ u ≤ σ ∧ Cube.N1 μ v ≤ 2 * σ := by
  refine decomposition (Cube.NU μ) (Cube.N1 μ) (Cube.N1_le_norm μ) A hσ hκ hM0 hM ?_ f hf
  intro h hv hU
  have hh := Cube.lp_measurable μ h
  -- `σ h` is bounded by one
  have hbd := scaled_le_one μ hh hσ (dual_from_L2 μ h hv)
  have hg1 : ∀ᵐ x ∂μ, ‖((σ • h : Lp ℂ 2 μ) : G → ℂ) x‖ ≤ 1 := by
    filter_upwards [Lp.coeFn_smul σ h, hbd] with x hx hb
    rw [hx, Pi.smul_apply, Complex.real_smul]
    exact hb
  -- and has `U` norm above `σ²`
  have hgU : σ ^ 2 < Cube.NU μ (σ • h) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg hσ.le, sq]
    exact mul_lt_mul_of_pos_left hU hσ
  obtain ⟨φ, hφA, hφ⟩ := h49 (σ • h) hg1 hgU
  refine ⟨φ, hφA, ?_⟩
  rw [real_inner_smul_left, abs_mul, abs_of_pos hσ] at hφ
  rw [div_le_iff₀ hσ, mul_comm]
  exact hφ

end

end OpenAI086.Manuscript.Decomposition

#print axioms OpenAI086.Manuscript.Decomposition.decomposition_L2
