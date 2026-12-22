import OpenAI086.Manuscript.Lemma48Triangle

/-!
# Lemma 4.8, last clause (p. 22): `‖g‖_U ≤ C ‖g‖_{2,[0,1)}` for supported functions

The paper (p. 22) defines `‖g‖_U` for `g` on `[0,1)` by extending `g` by zero to the circle
`T₁₆ = ℝ/16ℤ` with its probability Haar measure.  Here the extension is
`ext16 g = AddCircle.liftIoc 16 0 g`, which agrees with `g` on `(0, 16]`; for `g` vanishing off
`[0,1)` this is the extension by zero (up to the null point `16 ≡ 0`).

* `unorm_le_eLpNorm` — `‖f‖_U ≤ ‖f‖_{L²(μ)}` (from `gowers_le_L2`).
* `eLpNorm_ext16_le` — `‖ext16 g‖_{L²(T₁₆)} ≤ ‖g‖_{L²[0,1)}`: the circle measure is
  `volume / 16`, and `volume` on the circle is Lebesgue measure on `(0,16]`.
* `unorm_ext16_le` — **the last clause of Lemma 4.8**, with `C = 1`.

The measurability of `ext16 g` is taken as a hypothesis.
-/

namespace OpenAI086.Manuscript.Cube

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- `‖f‖_U ≤ ‖f‖₂`. -/
theorem unorm_le_eLpNorm {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    [MeasurableNeg G] [MeasurableSub₂ G] (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] (f : G → ℂ) (hf : Measurable f) :
    unorm μ f ≤ eLpNorm f 2 μ := by
  have h := gowers_le_L2 μ f hf
  calc unorm μ f ≤ (eLpNorm f 2 μ ^ 8) ^ ((1 : ℝ) / 8) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = eLpNorm f 2 μ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

variable [Fact ((0 : ℝ) < 16)]

/-- The extension of a function on `ℝ` to `T₁₆` through its values on `(0, 16]`. -/
def ext16 (g : ℝ → ℂ) : AddCircle (16 : ℝ) → ℂ := AddCircle.liftIoc 16 0 g

theorem eLpNorm_ext16_le (g : ℝ → ℂ) (hg : Measurable g) (hext : Measurable (ext16 g))
    (hsupp : ∀ x, x ∉ Ico (0 : ℝ) 1 → g x = 0) :
    eLpNorm (ext16 g) 2 AddCircle.haarAddCircle ≤ eLpNorm g 2 (volume.restrict (Ico 0 1)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hext.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hF : Measurable fun y => ‖ext16 g y‖ₑ ^ (2 : ℝ) := hext.enorm.pow_const _
  have hsub : (Function.support fun x => ‖g x‖ₑ ^ (2 : ℝ)) ⊆ Ico 0 1 := by
    intro x hx
    by_contra h
    refine (Function.mem_support.mp hx) ?_
    show ‖g x‖ₑ ^ (2 : ℝ) = 0
    rw [hsupp x h]
    simp
  calc ∫⁻ y, ‖ext16 g y‖ₑ ^ (2 : ℝ) ∂AddCircle.haarAddCircle
      ≤ ENNReal.ofReal 16 * ∫⁻ y, ‖ext16 g y‖ₑ ^ (2 : ℝ) ∂AddCircle.haarAddCircle :=
        le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (by norm_num))
    _ = ∫⁻ y, ‖ext16 g y‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ x in Ioc 0 (0 + 16), ‖ext16 g (x : AddCircle (16 : ℝ))‖ₑ ^ (2 : ℝ) :=
        ((AddCircle.measurePreserving_mk 16 0).lintegral_comp hF).symm
    _ = ∫⁻ x in Ioc 0 (0 + 16), ‖g x‖ₑ ^ (2 : ℝ) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        show ‖AddCircle.liftIoc 16 0 g (x : AddCircle (16 : ℝ))‖ₑ ^ (2 : ℝ) = ‖g x‖ₑ ^ (2 : ℝ)
        rw [AddCircle.liftIoc_coe_apply hx]
    _ ≤ ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in Ico 0 1, ‖g x‖ₑ ^ (2 : ℝ) := (setLIntegral_eq_of_support_subset hsub).symm

/-- **Lemma 4.8, last clause**: for `g` supported in `[0,1)`, `‖g‖_U ≤ ‖g‖_{2,[0,1)}`. -/
theorem unorm_ext16_le [MeasurableAdd₂ (AddCircle (16 : ℝ))]
    [MeasurableNeg (AddCircle (16 : ℝ))] [MeasurableSub₂ (AddCircle (16 : ℝ))]
    [(AddCircle.haarAddCircle (T := (16 : ℝ))).IsNegInvariant]
    (g : ℝ → ℂ) (hg : Measurable g) (hext : Measurable (ext16 g))
    (hsupp : ∀ x, x ∉ Ico (0 : ℝ) 1 → g x = 0) :
    unorm AddCircle.haarAddCircle (ext16 g) ≤ eLpNorm g 2 (volume.restrict (Ico 0 1)) :=
  (unorm_le_eLpNorm _ _ hext).trans (eLpNorm_ext16_le g hg hext hsupp)

end

end OpenAI086.Manuscript.Cube

#print axioms OpenAI086.Manuscript.Cube.unorm_ext16_le
