import Mathlib

/-!
# Lemma 4.10 (p. 26): the `L¹`-duality bound `‖h‖_∞ ≤ σ⁻¹`

In the proof of Lemma 4.10 the separating vector `h` satisfies
`Re ⟨v, h⟩ ≤ 1` for every `v` in the `L¹` ball of radius `σ`, and the paper notes:
"the first inequality follows by testing bounded simple functions in the `L¹` ball; no
assumption that the `L¹` dual is represented by an arbitrary measure is needed."

`ae_norm_le_of_dual` proves exactly this on a probability space (normalized measure on `I`),
testing only bounded measurable `v`: if `Re ∫ conj(v) h ≤ 1` whenever `∫ |v| ≤ σ`, then
`|h| ≤ σ⁻¹` almost everywhere. The test functions are
`v = (σ / μ(S)) 1_S h/|h|` on the sets `S = {σ⁻¹ + 1/(k+1) < |h| ≤ k + 1}`.

Consequently `σ h` is bounded by one, the hypothesis of Lemma 4.9
(`scaled_le_one`), and `|⟨σh, φ⟩| ≥ κ` is `|⟨h, φ⟩| ≥ κ/σ`, the form of the
inverse hypothesis `hinv` in `Lemma410.lean`.
-/

namespace OpenAI086.Manuscript.Decomposition

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- **The `L¹`-duality bound.** -/
theorem ae_norm_le_of_dual (ν : Measure X) [IsProbabilityMeasure ν] {h : X → ℂ}
    (hh : Measurable h) {σ : ℝ} (hσ : 0 < σ)
    (hdual : ∀ v : X → ℂ, Measurable v → (∃ C, ∀ x, ‖v x‖ ≤ C) →
      ∫ x, ‖v x‖ ∂ν ≤ σ → (∫ x, conj (v x) * h x ∂ν).re ≤ 1) :
    ∀ᵐ x ∂ν, ‖h x‖ ≤ σ⁻¹ := by
  by_contra hne
  rw [ae_iff] at hne
  set T : ℕ → Set X := fun k =>
    {x | σ⁻¹ + 1 / ((k : ℝ) + 1) < ‖h x‖ ∧ ‖h x‖ ≤ (k : ℝ) + 1} with hT
  have hcover : {x | ¬ ‖h x‖ ≤ σ⁻¹} ⊆ ⋃ k, T k := by
    intro x hx
    simp only [mem_setOf_eq, not_le] at hx
    have hd : 0 < ‖h x‖ - σ⁻¹ := sub_pos.2 hx
    obtain ⟨k1, hk1⟩ := exists_nat_gt (1 / (‖h x‖ - σ⁻¹))
    obtain ⟨k2, hk2⟩ := exists_nat_gt ‖h x‖
    refine mem_iUnion.2 ⟨max k1 k2, show _ ∧ _ from ⟨?_, ?_⟩⟩
    · have h1 : (k1 : ℝ) ≤ (max k1 k2 : ℕ) := by exact_mod_cast le_max_left _ _
      have hk : 1 / (‖h x‖ - σ⁻¹) < ((max k1 k2 : ℕ) : ℝ) + 1 := by linarith
      have := (one_div_lt hd (by positivity)).1 hk
      linarith
    · have h2 : (k2 : ℝ) ≤ (max k1 k2 : ℕ) := by exact_mod_cast le_max_right _ _
      linarith
  obtain ⟨k, hk⟩ : ∃ k, 0 < ν (T k) :=
    exists_measure_pos_of_not_measure_iUnion_null fun h0 => hne (measure_mono_null hcover h0)
  set S := T k with hSdef
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const hh.norm).inter (measurableSet_le hh.norm measurable_const)
  set m : ℝ := ν.real S with hmdef
  have hm : 0 < m := ENNReal.toReal_pos hk.ne' (measure_ne_top ν S)
  have hm0 : m ≠ 0 := hm.ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  set δ : ℝ := 1 / ((k : ℝ) + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hS : ∀ x ∈ S, σ⁻¹ + δ < ‖h x‖ ∧ ‖h x‖ ≤ (k : ℝ) + 1 := fun x hx => hx
  have hpos : ∀ x ∈ S, 0 < ‖h x‖ := fun x hx => by
    have := (hS x hx).1
    have : 0 < σ⁻¹ := inv_pos.2 hσ
    linarith
  set c : ℝ := σ / m with hcdef
  have hc0 : 0 < c := div_pos hσ hm
  set v : X → ℂ := S.indicator fun x => (c : ℂ) * (h x / (‖h x‖ : ℂ)) with hv
  have hvm : Measurable v :=
    (measurable_const.mul (hh.div (Complex.measurable_ofReal.comp hh.norm))).indicator hSm
  have hvnorm : ∀ x, ‖v x‖ = S.indicator (fun _ => c) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [hv, Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_mul, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg hc0.le, div_self (hpos x hx).ne', mul_one]
    · rw [hv, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]
  have hbdd : ∀ x, ‖v x‖ ≤ c := fun x => by
    rw [hvnorm]
    by_cases hx : x ∈ S
    · exact le_of_eq (Set.indicator_of_mem hx _)
    · rw [Set.indicator_of_notMem hx]
      exact hc0.le
  have hint1 : ∫ x, ‖v x‖ ∂ν = σ := by
    rw [show (fun x => ‖v x‖) = S.indicator (fun _ => c) from funext hvnorm,
      integral_indicator_const _ hSm, smul_eq_mul, ← hmdef, hcdef]
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hpt : ∀ x, conj (v x) * h x = ((S.indicator (fun x => c * ‖h x‖) x : ℝ) : ℂ) := by
    intro x
    by_cases hx : x ∈ S
    · rw [hv, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hn : (‖h x‖ : ℂ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
      rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal,
        show (c : ℂ) * (conj (h x) / (‖h x‖ : ℂ)) * h x =
          (c : ℂ) * (conj (h x) * h x) / (‖h x‖ : ℂ) by ring,
        Complex.conj_mul', Complex.ofReal_mul, div_eq_iff hn]
      ring
    · rw [hv, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  have hre : (∫ x, conj (v x) * h x ∂ν).re = ∫ x, S.indicator (fun x => c * ‖h x‖) x ∂ν := by
    rw [integral_congr_ae (ae_of_all _ hpt), integral_complex_ofReal, Complex.ofReal_re]
  have hgi : Integrable (fun x => S.indicator (fun x => c * ‖h x‖) x) ν := by
    refine Integrable.of_bound ((measurable_const.mul hh.norm).indicator hSm).aestronglyMeasurable
      (c * ((k : ℝ) + 1)) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg hc0.le (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hS x hx).2 hc0.le
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
  have hlow : 1 + σ * δ ≤ ∫ x, S.indicator (fun x => c * ‖h x‖) x ∂ν := by
    have hconst : ∫ x, S.indicator (fun _ => c * (σ⁻¹ + δ)) x ∂ν = 1 + σ * δ := by
      rw [integral_indicator_const _ hSm, smul_eq_mul, ← hmdef, hcdef]
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [← hconst]
    refine integral_mono ((integrable_const _).indicator hSm) hgi fun x => ?_
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_left (hS x hx).1.le hc0.le
    · simp only [Set.indicator_of_notMem hx, le_refl]
  have hfin := hdual v hvm ⟨c, hbdd⟩ hint1.le
  rw [hre] at hfin
  have : 0 < σ * δ := mul_pos hσ hδ
  linarith

/-- Consequently `σ h` is bounded by one almost everywhere. -/
theorem scaled_le_one (ν : Measure X) [IsProbabilityMeasure ν] {h : X → ℂ}
    (hh : Measurable h) {σ : ℝ} (hσ : 0 < σ)
    (hdual : ∀ v : X → ℂ, Measurable v → (∃ C, ∀ x, ‖v x‖ ≤ C) →
      ∫ x, ‖v x‖ ∂ν ≤ σ → (∫ x, conj (v x) * h x ∂ν).re ≤ 1) :
    ∀ᵐ x ∂ν, ‖(σ : ℂ) * h x‖ ≤ 1 := by
  filter_upwards [ae_norm_le_of_dual ν hh hσ hdual] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
  calc σ * ‖h x‖ ≤ σ * σ⁻¹ := mul_le_mul_of_nonneg_left hx hσ.le
    _ = 1 := mul_inv_cancel₀ hσ.ne'

end

end OpenAI086.Manuscript.Decomposition

#print axioms OpenAI086.Manuscript.Decomposition.ae_norm_le_of_dual
