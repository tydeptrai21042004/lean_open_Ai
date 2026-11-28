import OpenAI086.Native.LocalForm

/-! Direct continuous two-pair estimate. Only Tonelli, translation invariance
of Lebesgue measure and Mathlib's ordinary Holder inequality are used.
This is a native L2 component of Lemma 2.1, not its full exponent polytope.
Mathlib API documentation: MeasureTheory.Measure.Prod and
MeasureTheory.Integral.MeanInequalities. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- Adjacent progression coordinates have determinant one, proved at the
level of actual nonnegative integrals by two translations and Tonelli. -/
theorem adjacent_pair_integral (a : ℝ) (F G : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ x : ℝ, ∫⁻ t : ℝ, F (x+a*t) * G (x+(a+1)*t)) =
      (∫⁻ u : ℝ, F u) * (∫⁻ v : ℝ, G v) := by
  have hm : Measurable (fun z : ℝ × ℝ => F (z.1+a*z.2) * G (z.1+(a+1)*z.2)) :=
    (hF.comp (by fun_prop)).mul (hG.comp (by fun_prop))
  have hm' : Measurable (fun z : ℝ × ℝ => F z.1 * G (z.1+z.2)) :=
    (hF.comp measurable_fst).mul (hG.comp (by fun_prop))
  have hshift (t : ℝ) :
      (∫⁻ x : ℝ, F (x+a*t) * G (x+(a+1)*t)) =
        ∫⁻ u : ℝ, F u * G (u+t) := by
    calc
      _ = ∫⁻ x : ℝ, (fun u => F u * G (u+t)) (x+a*t) := by
        apply lintegral_congr
        intro x
        congr 1
        congr 1 <;> ring
      _ = _ := by rw [lintegral_add_right_eq_self]
  have hsecond (u : ℝ) : (∫⁻ t : ℝ, F u * G (u+t)) = F u * ∫⁻ v : ℝ, G v := by
    rw [lintegral_const_mul _ (hG.comp (by fun_prop : Measurable (fun t : ℝ => u+t)))]
    congr 1
    simpa only [add_comm u] using (lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) G u)
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ x : ℝ, F (x+a*t) * G (x+(a+1)*t) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t : ℝ, ∫⁻ u : ℝ, F u * G (u+t) := lintegral_congr hshift
    _ = ∫⁻ u : ℝ, ∫⁻ t : ℝ, F u * G (u+t) :=
      (lintegral_lintegral_swap hm'.aemeasurable).symm
    _ = ∫⁻ u : ℝ, F u * ∫⁻ v : ℝ, G v := lintegral_congr hsecond
    _ = _ := lintegral_mul_const _ hF

/-- Four nonnegative functions, paired in the adjacent slots (0,1),(2,3).
No joint integrability or finite square mass is assumed. -/
theorem four_L2_positive (F : Fin 4 → ℝ → ℝ≥0∞) (hF : ∀ j, Measurable (F j)) :
    (∫⁻ z : ℝ × ℝ, ∏ j : Fin 4, F j (progressionCoordinate z.1 z.2 j)) ≤
      ((∫⁻ u : ℝ, (F 0 u)^2) * (∫⁻ u : ℝ, (F 1 u)^2)) ^ (1/2 : ℝ) *
      ((∫⁻ u : ℝ, (F 2 u)^2) * (∫⁻ u : ℝ, (F 3 u)^2)) ^ (1/2 : ℝ) := by
  let A : ℝ × ℝ → ℝ≥0∞ := fun z => F 0 z.1 * F 1 (z.1+z.2)
  let B : ℝ × ℝ → ℝ≥0∞ := fun z => F 2 (z.1+2*z.2) * F 3 (z.1+3*z.2)
  have hA : Measurable A := ((hF 0).comp measurable_fst).mul ((hF 1).comp (by fun_prop))
  have hB : Measurable B := ((hF 2).comp (by fun_prop)).mul ((hF 3).comp (by fun_prop))
  have hAB : (fun z : ℝ × ℝ => ∏ j : Fin 4, F j (progressionCoordinate z.1 z.2 j)) =
      fun z => A z * B z := by
    funext z
    simp [A, B, progressionCoordinate, Fin.prod_univ_succ, mul_assoc]
  have hAsq : (∫⁻ z : ℝ × ℝ, (A z)^2) =
      (∫⁻ u : ℝ, (F 0 u)^2) * (∫⁻ u : ℝ, (F 1 u)^2) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hA.pow_const 2).aemeasurable]
    simpa [A, mul_pow] using adjacent_pair_integral 0 (fun u => (F 0 u)^2)
      (fun u => (F 1 u)^2) ((hF 0).pow_const 2) ((hF 1).pow_const 2)
  have hBsq : (∫⁻ z : ℝ × ℝ, (B z)^2) =
      (∫⁻ u : ℝ, (F 2 u)^2) * (∫⁻ u : ℝ, (F 3 u)^2) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hB.pow_const 2).aemeasurable]
    simpa [B, mul_pow] using adjacent_pair_integral 2 (fun u => (F 2 u)^2)
      (fun u => (F 3 u)^2) ((hF 2).pow_const 2) ((hF 3).pow_const 2)
  have hp : Real.HolderConjugate 2 2 := by
    first | exact Real.HolderConjugate.two_two | norm_num [Real.holderConjugate_iff] | exact?
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (ℝ × ℝ)) hp
    hA.aemeasurable hB.aemeasurable
  rw [hAB, ← hAsq, ← hBsq]
  simpa [Pi.mul_apply, ← ENNReal.rpow_natCast] using hh

end OpenAI086.Native
#print axioms OpenAI086.Native.adjacent_pair_integral
#print axioms OpenAI086.Native.four_L2_positive
