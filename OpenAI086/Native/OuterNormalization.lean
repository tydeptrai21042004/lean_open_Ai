import OpenAI086.Native.OuterSparse
import OpenAI086.Native.LocalQ

/-! Lemma 2.4, pp. 4–5: actual q-averages, zero-root case and simultaneous
normalization by 16^(1/q) a_j. No finite surrogate for the local form. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

abbrev outerLength (L : V41Lattice) (I : V41Cell) : ℝ≥0∞ :=
  ENNReal.ofReal (L.scale I.1)

def outerDensity (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.rpow ‖f x‖ q)

def outerAverage (L : V41Lattice) (I : V41Cell) (q : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  (outerLength L I)⁻¹ * ∫⁻ x in v41Interval L I, outerDensity q f x

theorem outer_length_ne_zero (L : V41Lattice) (I : V41Cell) : outerLength L I ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (L.scale_pos I.1)).ne'

theorem outer_average_mass (L : V41Lattice) (I : V41Cell) (q : ℝ) (f : ℝ → ℂ) :
    (∫⁻ x in v41Interval L I, outerDensity q f x) = outerAverage L I q f * outerLength L I := by
  unfold outerAverage
  rw [mul_right_comm, ENNReal.inv_mul_cancel (outer_length_ne_zero L I) ENNReal.ofReal_ne_top, one_mul]

theorem outer_norm_average (L : V41Lattice) (I : V41Cell) (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume) :
    v41LocalNorm L I (ENNReal.ofReal q) f = (outerAverage L I q f) ^ q⁻¹ := by
  unfold v41LocalNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top (cell_memLp L I hf).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hq.le, lintegral_smul_measure, smul_eq_mul]
  have he (x : ℝ) : ‖f x‖ₑ ^ q = outerDensity q f x := by
    unfold outerDensity
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
  simp_rw [he] <;> rfl

theorem outer_average_finite (L : V41Lattice) (I : V41Cell) (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume) : outerAverage L I q f ≠ ⊤ := by
  have h := (cell_memLp L I hf).eLpNorm_lt_top
  change v41LocalNorm L I (ENNReal.ofReal q) f < ⊤ at h
  rw [outer_norm_average L I q hq f hf] at h
  exact ((ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hq)).mp h).ne

theorem outer_average_zero_descendant (L : V41Lattice) (I R : V41Cell) (q : ℝ)
    (f : ℝ → ℂ) (hs : v41Interval L I ⊆ v41Interval L R)
    (hz : outerAverage L R q f = 0) : outerAverage L I q f = 0 := by
  have hr := outer_average_mass L R q f
  rw [hz, zero_mul] at hr
  have h : (∫⁻ x in v41Interval L I, outerDensity q f x) ≤
      ∫⁻ x in v41Interval L R, outerDensity q f x :=
    lintegral_mono' (Measure.restrict_mono hs le_rfl) le_rfl
  rw [hr] at h
  simp [outerAverage, le_antisymm h (zero_le _)]

/-- A zero root average in any slot forces every actual local summand
below the root to vanish, by the local Lq estimate of V92. -/
theorem outer_zero_root_sum (L : V41Lattice) (R : V41Cell) (S : Finset V41Cell)
    (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hw : ∀ I ∈ S, V41Admissible L I c0 C0 (w I)) (hf : V41CompactInputs q f)
    (hs : ∀ I ∈ S, v41Interval L I ⊆ v41Interval L R)
    (j : Fin 4) (hz : outerAverage L R q (f j) = 0) : v41LocalSum L S w f = 0 := by
  unfold v41LocalSum
  apply Finset.sum_eq_zero
  intro I hI
  have hj := outer_average_zero_descendant L I R q (f j) (hs I hI) hz
  have hn : v41LocalNorm L I (ENNReal.ofReal q) (f j) = 0 := by
    rw [outer_norm_average L I q (by linarith) (f j) (hf j).2, hj,
      ENNReal.zero_rpow_of_pos (by positivity : 0 < q⁻¹)]
  have hp : (∏ i : Fin 4, v41LocalNorm L I (ENNReal.ofReal q) (f i)) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ j) hn
  have h := local_q_bound c0 C0 q hc hq L I (w I) f (hw I hI) (fun i => (hf i).2)
  rw [hp, mul_zero] at h
  rw [le_antisymm h (zero_le _), mul_zero]

/-- Exact mass-to-norm conversion of the retained-cell threshold. -/
theorem outer_norm_of_mass_le (L : V41Lattice) (R I : V41Cell) (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume)
    (h : (∫⁻ x in v41Interval L I, outerDensity q f x) ≤
      16 * outerAverage L R q f * outerLength L I) :
    v41LocalNorm L I (ENNReal.ofReal q) f ≤
      (16 : ℝ≥0∞)^q⁻¹ * v41LocalNorm L R (ENNReal.ofReal q) f := by
  have ha : outerAverage L I q f ≤ 16 * outerAverage L R q f := by
    rw [outer_average_mass L I q f] at h
    exact (ENNReal.mul_le_mul_iff_right (outer_length_ne_zero L I) ENNReal.ofReal_ne_top).mp h
  rw [outer_norm_average L I q hq f hf, outer_norm_average L R q hq f hf,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.le)]
  exact ENNReal.rpow_le_rpow ha (inv_nonneg.mpr hq.le)

/-- Normalizing divisor in the manuscript, as a positive finite extended real. -/
def outerDivisor (L : V41Lattice) (R : V41Cell) (q : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  (16 : ℝ≥0∞)^q⁻¹ * v41LocalNorm L R (ENNReal.ofReal q) f

theorem outer_divisor_finite (L : V41Lattice) (R : V41Cell) (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume) : outerDivisor L R q f ≠ ⊤ := by
  apply ne_of_lt
  unfold outerDivisor
  apply ENNReal.mul_lt_top
  · exact (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hq)).2 (by norm_num)
  · exact (cell_memLp L R hf).eLpNorm_lt_top

theorem outer_divisor_ne_zero (L : V41Lattice) (R : V41Cell) (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (hf : MemLp f (ENNReal.ofReal q) volume)
    (hz : outerAverage L R q f ≠ 0) : outerDivisor L R q f ≠ 0 := by
  unfold outerDivisor
  rw [outer_norm_average L R q hq f hf]
  apply mul_ne_zero
  · first
    | exact ENNReal.rpow_ne_zero_of_ne_zero (by norm_num) _
    | exact?
  · first
    | exact ENNReal.rpow_ne_zero_of_ne_zero hz _
    | exact?

/-- Proposition 2.3 at a fixed choice of q, c, A, with exactly its
original rooted-tree and summation-subset quantifiers. -/
def OuterNormalizedAt (c0 C0 q : ℝ) (c A : ℝ≥0∞) (N : ℕ) : Prop :=
  ∀ (L : V41Lattice) (T S : Finset V41Cell) (R : V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
    V41RootedTree L T R → S ⊆ T → V41DepthRange S N →
    (∀ I ∈ S, V41Admissible L I c0 C0 (w I)) →
    (∀ j, AEStronglyMeasurable (f j) volume) →
    (∀ I ∈ T, ∀ j, v41LocalNorm L I (ENNReal.ofReal q) (f j) ≤ 1) →
    v41LocalSum L S w f ≤ (A + c * v41CN c0 C0 q N) * outerLength L R

/-- Apply Proposition 2.3 on one retained segment. The argument scales the
actual four input functions, not only a scalar summary of their norms. -/
theorem outer_normalized_segment (L : V41Lattice) (T S : Finset V41Cell) (R : V41Cell)
    (c0 C0 q : ℝ) (hq : 0 < q) (c A : ℝ≥0∞) (N : ℕ)
    (hp : OuterNormalizedAt c0 C0 q c A N)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (hT : V41RootedTree L T R) (hS : S ⊆ T) (hd : V41DepthRange S N)
    (hw : ∀ I ∈ S, V41Admissible L I c0 C0 (w I)) (hf : V41CompactInputs q f)
    (hz : ∀ j, outerAverage L R q (f j) ≠ 0)
    (hkeep : ∀ I ∈ T, ∀ j, v41LocalNorm L I (ENNReal.ofReal q) (f j) ≤ outerDivisor L R q (f j)) :
    v41LocalSum L S w f ≤
      ((16 : ℝ≥0∞)^q⁻¹)^4 * (A + c * v41CN c0 C0 q N) *
        (outerLength L R * ∏ j, v41LocalNorm L R (ENNReal.ofReal q) (f j)) := by
  let d := fun j : Fin 4 => outerDivisor L R q (f j)
  have hd0 (j : Fin 4) : d j ≠ 0 := outer_divisor_ne_zero L R q hq _ (hf j).2 (hz j)
  have hdf (j : Fin 4) : d j ≠ ⊤ := outer_divisor_finite L R q hq _ (hf j).2
  let a := fun j : Fin 4 => ((d j).toReal : ℂ)
  have ha (j : Fin 4) : ‖a j‖ₑ = d j := by
    simp [a, ← ofReal_norm, Complex.norm_real, abs_of_nonneg ENNReal.toReal_nonneg, hdf j]
  have ha0 (j : Fin 4) : a j ≠ 0 := by
    intro h
    have hh := ha j
    rw [h, enorm_zero] at hh
    exact hd0 j hh.symm
  let g := fun (j : Fin 4) (x : ℝ) => (a j)⁻¹ * f j x
  have hg (j : Fin 4) : AEStronglyMeasurable (g j) volume := (hf j).2.aestronglyMeasurable.const_mul _
  have hn (I : V41Cell) (hI : I ∈ T) (j : Fin 4) : v41LocalNorm L I (ENNReal.ofReal q) (g j) ≤ 1 := by
    unfold v41LocalNorm
    change eLpNorm (fun x => (a j)⁻¹ * f j x) _ _ ≤ 1
    have hs : eLpNorm (fun x => (a j)⁻¹ * f j x) (ENNReal.ofReal q) (cellMeasure L I) =
        ‖(a j)⁻¹‖ₑ * eLpNorm (f j) (ENNReal.ofReal q) (cellMeasure L I) := by
      first
      | rw [eLpNorm_const_mul]
      | exact?
    rw [hs, enorm_inv, ha]
    change (d j)⁻¹ * v41LocalNorm L I (ENNReal.ofReal q) (f j) ≤ 1
    exact (_root_.mul_le_mul_right (hkeep I hI j) _).trans_eq (ENNReal.inv_mul_cancel (hd0 j) (hdf j))
  have h := hp L T S R w g hT hS hd hw hg hn
  have hf_eq : f = fun j x => a j * g j x := by
    funext j x
    simp [g, ← mul_assoc, ha0 j]
  have hscale (I : V41Cell) : ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) f‖ =
      (∏ j, d j) * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) g‖ := by
    conv_lhs => rw [hf_eq]
    rw [local_form_scale]
    simp only [← ofReal_norm, enorm_mul]
    have he : ‖∏ j, a j‖ₑ = ∏ j, ‖a j‖ₑ := by
      first
      | exact enorm_prod _ _
      | simp [Fin.prod_univ_succ, enorm_mul]
    rw [he]
    simp_rw [ha]
  have hprod : (∏ j, d j) = ((16 : ℝ≥0∞)^q⁻¹)^4 *
      ∏ j, v41LocalNorm L R (ENNReal.ofReal q) (f j) := by
    simp [d, outerDivisor, Finset.prod_mul_distrib]
  calc
    v41LocalSum L S w f = (∏ j, d j) * v41LocalSum L S w g := by
      unfold v41LocalSum
      simp_rw [hscale, Finset.mul_sum, mul_left_comm]
    _ ≤ (∏ j, d j) * ((A + c * v41CN c0 C0 q N) * outerLength L R) := _root_.mul_le_mul_right h _
    _ = _ := by rw [hprod]; ac_rfl

end OpenAI086.Native
