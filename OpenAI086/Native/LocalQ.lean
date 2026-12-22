import OpenAI086.Native.LocalL2
import OpenAI086.Native.LeastBound

/-! V92: the equal-exponent continuous local estimate and its finite-depth
consequences. This is a proof candidate, pending compilation against the
pinned Mathlib. No paper-specific analytic estimate is taken as a premise.
It does not prove the entire exponent polytope of Lemma 2.1. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- A progression coordinate pulls back Lebesgue null sets to null sets,
including slot zero. Use translation in the first variable, not an
incorrect claim that the projection preserves infinite Lebesgue measure. -/
theorem progression_quasi_preserving (j : Fin 4) :
    QuasiMeasurePreserving (fun z : ℝ × ℝ => progressionCoordinate z.1 z.2 j)
      volume volume := by
  rw [Measure.volume_eq_prod]
  apply QuasiMeasurePreserving.prod_of_left
  · exact (show Measurable (fun z : ℝ × ℝ => progressionCoordinate z.1 z.2 j) by
      unfold progressionCoordinate
      fun_prop).aemeasurable
  · apply Filter.Eventually.of_forall
    intro t
    change QuasiMeasurePreserving (fun x : ℝ => x + (j.val : ℝ)*t) volume volume
    exact (measurePreserving_add_right volume ((j.val : ℝ)*t)).quasiMeasurePreserving

/-- Simultaneous changes of representatives in all four inputs. -/
theorem local_integrand_congr_ae (w : ℝ → ℝ → ℂ) (f g : Fin 4 → ℝ → ℂ)
    (h : ∀ j, f j =ᵐ[volume] g j) :
    localIntegrand w f =ᵐ[(volume : Measure (ℝ × ℝ))] localIntegrand w g := by
  have hj (j : Fin 4) : ∀ᵐ z : ℝ × ℝ ∂volume,
      f j (progressionCoordinate z.1 z.2 j) = g j (progressionCoordinate z.1 z.2 j) := by
    exact (progression_quasi_preserving j).ae_eq_comp (h j)
  filter_upwards [ae_all_iff.mpr hj] with z hz
  unfold localIntegrand
  congr 1
  exact Finset.prod_congr rfl (fun j _ => hz j)

/-- This also applies to non-Borel representatives: equality of the
iterated integrals follows from the product a.e. identity by Fubini's
null-set theorem, independently of any integrability claim. -/
theorem local_form_congr_ae (r : ℝ) (w : ℝ → ℝ → ℂ) (f g : Fin 4 → ℝ → ℂ)
    (h : ∀ j, f j =ᵐ[volume] g j) :
    fourLinearLocalForm r w f = fourLinearLocalForm r w g := by
  have he := local_integrand_congr_ae w f g h
  rw [Measure.volume_eq_prod] at he
  have hs := Measure.ae_ae_of_ae_prod he
  unfold fourLinearLocalForm
  congr 1
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  exact integral_congr_ae hx

/-- Normalized L² norm in terms of the unnormalized local square mass. -/
theorem local_norm_two_mass (L : V41Lattice) (I : V41Cell) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f (cellMeasure L I)) :
    v41LocalNorm L I 2 f =
      ((ENNReal.ofReal (L.scale I.1))⁻¹ * cellSquareMass L I f) ^ (1/2 : ℝ) := by
  unfold v41LocalNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf]
  norm_num [cellSquareMass, lintegral_smul_measure, smul_eq_mul, ENNReal.rpow_two, one_div]

/-- The two square roots give one inverse length, even for zero masses. -/
theorem normalized_pair_root (a u v : ℝ≥0∞) :
    (a*u) ^ (1/2 : ℝ) * (a*v) ^ (1/2 : ℝ) = a * (u*v) ^ (1/2 : ℝ) := by
  have h : a ^ (1/2 : ℝ) * a ^ (1/2 : ℝ) = a := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/2)]
  calc
    _ = (a ^ (1/2 : ℝ) * a ^ (1/2 : ℝ)) *
        (u ^ (1/2 : ℝ) * v ^ (1/2 : ℝ)) := by ac_rfl
    _ = _ := by rw [h]

/-- Finite normalized L² norm implies finite unnormalized square mass. -/
theorem cell_square_mass_finite (L : V41Lattice) (I : V41Cell) (f : ℝ → ℂ)
    (hf : MemLp f 2 (cellMeasure L I)) : cellSquareMass L I f < ⊤ := by
  have h := hf.eLpNorm_lt_top
  change v41LocalNorm L I 2 f < ⊤ at h
  rw [local_norm_two_mass L I f hf.aestronglyMeasurable] at h
  have hp := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1/2)).mp h
  by_contra hn
  have ht : cellSquareMass L I f = ⊤ := top_unique (not_lt.mp hn)
  rw [ht, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hp
  exact (lt_irrefl ⊤) hp

/-- Equal-exponent local bound for Borel measurable inputs, using the
actual admissible kernel and normalized cell measure. -/
theorem local_q_bound_measurable (L : V41Lattice) (I : V41Cell) (c0 C0 q : ℝ)
    (hc : 0 < c0) (hq : 2 ≤ q) (w : ℝ → ℝ → ℂ) (hw : V41Admissible L I c0 C0 w)
    (f : Fin 4 → ℝ → ℂ) (hm : ∀ j, Measurable (f j))
    (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume) :
    ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) w f‖ ≤
      ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) * ∏ j, v41LocalNorm L I (ENNReal.ofReal q) (f j) := by
  letI : IsProbabilityMeasure (cellMeasure L I) := cell_probability L I
  have hp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq
  have h2 (j : Fin 4) : MemLp (f j) 2 (cellMeasure L I) :=
    (cell_memLp L I (hf j)).mono_exponent hp
  have hfin (j : Fin 4) := cell_square_mass_finite L I (f j) (h2 j)
  have hi := local_integrable_of_square_mass L I c0 C0 hc w hw f hm hfin
  have hb := local_L2_square_mass L I c0 C0 hc w hw f hm
  have hnorm (j : Fin 4) : v41LocalNorm L I 2 (f j) ≤
      v41LocalNorm L I (ENNReal.ofReal q) (f j) := by
    unfold v41LocalNorm
    exact eLpNorm_le_eLpNorm_of_exponent_le hp
  let a : ℝ≥0∞ := (ENNReal.ofReal (L.scale I.1))⁻¹
  let m : Fin 4 → ℝ≥0∞ := fun j => cellSquareMass L I (f j)
  let D : ℝ≥0∞ := ENNReal.ofReal (Real.rpow (2*C0) (2*C0))
  have he : a^2 * (D * ((m 0*m 1) ^ (1/2 : ℝ) * (m 2*m 3) ^ (1/2 : ℝ))) =
      D * ∏ j, v41LocalNorm L I 2 (f j) := by
    have hn (j : Fin 4) := local_norm_two_mass L I (f j) (h2 j).aestronglyMeasurable
    simp_rw [hn]
    change a^2 * (D * ((m 0*m 1) ^ (1/2 : ℝ) * (m 2*m 3) ^ (1/2 : ℝ))) =
      D * ∏ j : Fin 4, (a*m j) ^ (1/2 : ℝ)
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change a^2 * (D * ((m 0*m 1) ^ (1/2 : ℝ) * (m 2*m 3) ^ (1/2 : ℝ))) =
      D * ((a*m 0) ^ (1/2 : ℝ) * ((a*m 1) ^ (1/2 : ℝ) *
        ((a*m 2) ^ (1/2 : ℝ) * (a*m 3) ^ (1/2 : ℝ))))
    calc
      _ = D * (((a*m 0) ^ (1/2 : ℝ) * (a*m 1) ^ (1/2 : ℝ)) *
          ((a*m 2) ^ (1/2 : ℝ) * (a*m 3) ^ (1/2 : ℝ))) := by
        rw [normalized_pair_root, normalized_pair_root, pow_two]
        ac_rfl
      _ = _ := by ac_rfl
  calc
    _ ≤ v41AbsoluteLocalForm (L.scale I.1) w f :=
      local_form_le_absolute _ (L.scale_pos I.1) w f hi
    _ = a^2 * ∫⁻ z : ℝ × ℝ, ‖localIntegrand w f z‖ₑ := by
      unfold v41AbsoluteLocalForm
      simp only [localIntegrand_enorm, a]
    _ ≤ a^2 * (D * ((m 0*m 1) ^ (1/2 : ℝ) * (m 2*m 3) ^ (1/2 : ℝ))) :=
      _root_.mul_le_mul_right hb _
    _ = D * ∏ j, v41LocalNorm L I 2 (f j) := he
    _ ≤ _ := _root_.mul_le_mul_right (Finset.prod_le_prod fun j _ => hnorm j) D

/-- Full input class of the paper's preliminary depth argument, without
assuming LocalQBound. Representatives are chosen only after proving
that all four progression coordinates preserve a.e. equality. -/
theorem local_q_bound (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q) :
    LocalQBound c0 C0 q (ENNReal.ofReal (Real.rpow (2*C0) (2*C0))) := by
  intro L I w f hw hf
  let g : Fin 4 → ℝ → ℂ := fun j => (hf j).aestronglyMeasurable.mk (f j)
  have hg (j : Fin 4) : Measurable (g j) := (hf j).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he (j : Fin 4) : f j =ᵐ[volume] g j := (hf j).aestronglyMeasurable.ae_eq_mk
  have hmem (j : Fin 4) : MemLp (g j) (ENNReal.ofReal q) volume := (hf j).congr (he j)
  have hec (j : Fin 4) : f j =ᵐ[cellMeasure L I] g j := by
    have hr : f j =ᵐ[volume.restrict (v41Interval L I)] g j := ae_restrict_of_ae (he j)
    change f j =ᵐ[(ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (v41Interval L I)] g j
    change ∀ᵐ x ∂((ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (v41Interval L I)),
      f j x = g j x
    change ∀ᵐ x ∂(volume.restrict (v41Interval L I)), f j x = g j x at hr
    rw [ae_iff] at hr ⊢
    rw [Measure.smul_apply, smul_eq_mul, hr, mul_zero]
  have hnorm (j : Fin 4) : v41LocalNorm L I (ENNReal.ofReal q) (f j) =
      v41LocalNorm L I (ENNReal.ofReal q) (g j) := eLpNorm_congr_ae (hec j)
  rw [local_form_congr_ae _ w f g he]
  simp_rw [hnorm]
  exact local_q_bound_measurable L I c0 C0 q hc hq w hw g hg hmem

/-- C_N ≤ C N on the actual class of admissible kernels and compact Lq
inputs; no extra LocalQBound premise in this declaration. -/
theorem CN_le_depth_native (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q) (N : ℕ) :
    v41CN c0 C0 q N ≤ ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) * (N : ℝ≥0∞) :=
  CN_le_depth c0 C0 q _ N ENNReal.ofReal_ne_top (local_q_bound c0 C0 q hc hq) hq

theorem CN_finite_native (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q) (N : ℕ) :
    v41CN c0 C0 q N < ⊤ :=
  CN_finite c0 C0 q _ N ENNReal.ofReal_ne_top (local_q_bound c0 C0 q hc hq) hq

/-- Least-bound property on finite maximal integrals, using the new local
estimate instead of assuming the local analytic input. -/
theorem CN_spec_finite_native (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q)
    (N : ℕ) (L : V41Lattice) (S : Finset V41Cell) (w : V41Cell → ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (hd : V41DepthRange S N)
    (hw : ∀ I ∈ S, V41Admissible L I c0 C0 (w I)) (hf : V41CompactInputs q f)
    (ht : v41MaximalIntegral q f ≠ ⊤) :
    v41LocalSum L S w f ≤ v41CN c0 C0 q N * v41MaximalIntegral q f :=
  CN_spec_finite c0 C0 q _ N ENNReal.ofReal_ne_top (local_q_bound c0 C0 q hc hq)
    hq L S w f hd hw hf ht

end OpenAI086.Native
