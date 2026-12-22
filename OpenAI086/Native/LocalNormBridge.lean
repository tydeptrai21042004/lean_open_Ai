import OpenAI086.Native.LocalMixed
import OpenAI086.Native.OuterNormalization

/-! V98: connect the actual mixed-moment estimate to normalized Mathlib
Lp norms. These are source candidates, not kernel-verified. The finite
exponent result below allows arbitrary a.e. strongly measurable scalar
inputs and strictly positive finite norm upper bounds. The L∞ case is
handled separately at the local-moment interface; the unrestricted
extended-real statement V41Lemma21Scalar is not claimed. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- A.e. equality for the actual positive local integral, including
functions not themselves Borel measurable. -/
theorem v98_absolute_congr_ae (r : ℝ) (w : ℝ → ℝ → ℂ)
    (f g : Fin 4 → ℝ → ℂ) (he : ∀ j, f j =ᵐ[volume] g j) :
    v41AbsoluteLocalForm r w f = v41AbsoluteLocalForm r w g := by
  have hj (j : Fin 4) : ∀ᵐ z : ℝ × ℝ ∂volume,
      f j (progressionCoordinate z.1 z.2 j) = g j (progressionCoordinate z.1 z.2 j) :=
    (progression_quasi_preserving j).ae_eq_comp (he j)
  unfold v41AbsoluteLocalForm
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr hj] with z hz
  have hp : (∏ j : Fin 4, ‖f j (progressionCoordinate z.1 z.2 j)‖) =
      ∏ j : Fin 4, ‖g j (progressionCoordinate z.1 z.2 j)‖ :=
    Finset.prod_congr rfl (fun j _ => congrArg norm (hz j))
  rw [hp]

/-- Global null sets remain null on each normalized cell. -/
theorem v98_cell_congr_ae (L : V41Lattice) (I : V41Cell)
    (f g : ℝ → ℂ) (h : f =ᵐ[volume] g) : f =ᵐ[cellMeasure L I] g := by
  have hr : f =ᵐ[volume.restrict (v41Interval L I)] g := ae_restrict_of_ae h
  change ∀ᵐ x ∂((ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (v41Interval L I)), f x = g x
  change ∀ᵐ x ∂(volume.restrict (v41Interval L I)), f x = g x at hr
  rw [ae_iff] at hr ⊢
  rw [Measure.smul_apply, smul_eq_mul, hr, mul_zero]

/-- The normalized p-moment identity needs only local a.e. measurability,
not a global Lp hypothesis. It is valid for zero and infinite moments. -/
theorem v98_norm_average (L : V41Lattice) (I : V41Cell) (p : ℝ) (hp : 0 < p)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (cellMeasure L I)) :
    v41LocalNorm L I (ENNReal.ofReal p) f = (outerAverage L I p f) ^ p⁻¹ := by
  unfold v41LocalNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf]
  simp only [ENNReal.toReal_ofReal hp.le, lintegral_smul_measure, smul_eq_mul]
  have he (x : ℝ) : ‖f x‖ₑ ^ p = outerDensity p f x := by
    unfold outerDensity
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  simp_rw [he] <;> rfl

/-- Raise the norm inequality to p; then recover the unnormalized
moment of the function divided by a strictly positive upper bound.
The factor of the cell length is exact. -/
theorem v98_moment_of_norm_le (L : V41Lattice) (I : V41Cell)
    (p A : ℝ) (hp : 0 < p) (hA : 0 < A) (f : ℝ → ℂ)
    (hf : Measurable f)
    (hn : v41LocalNorm L I (ENNReal.ofReal p) f ≤ ENNReal.ofReal A) :
    (∫⁻ x in v41Interval L I, ENNReal.ofReal ((‖f x‖ / A)^p)) ≤ outerLength L I := by
  let r := outerLength L I
  let B := ENNReal.ofReal A
  let Q := outerAverage L I p f
  have hnorm := v98_norm_average L I p hp f hf.aestronglyMeasurable
  have hQ : Q ^ p⁻¹ ≤ B := by
    rw [hnorm] at hn
    exact hn
  have hpow := ENNReal.rpow_le_rpow hQ hp.le
  have hQ' : Q ≤ B ^ p := by
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hB0 : B ^ p ≠ 0 := by
    have hB : B ≠ 0 := (ENNReal.ofReal_pos.mpr hA).ne'
    first | exact ENNReal.rpow_ne_zero_of_ne_zero hB _ | exact?
  have hBt : B ^ p ≠ ⊤ :=
    ((ENNReal.rpow_lt_top_iff_of_pos hp).2 ENNReal.ofReal_lt_top).ne
  have hpoint (x : ℝ) : ENNReal.ofReal ((‖f x‖ / A)^p) =
      (B ^ p)⁻¹ * outerDensity p f x := by
    rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hA.le),
      Real.inv_rpow hA.le, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    unfold outerDensity B
    rw [ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hA _),
      ENNReal.ofReal_rpow_of_nonneg hA.le hp.le]
    ac_rfl
  have hm : Measurable (outerDensity p f) := by
    unfold outerDensity
    fun_prop
  simp_rw [hpoint]
  rw [lintegral_const_mul _ hm, outer_average_mass]
  change (B ^ p)⁻¹ * (Q*r) ≤ r
  calc
    _ ≤ (B ^ p)⁻¹ * ((B ^ p)*r) := _root_.mul_le_mul_right (_root_.mul_le_mul_left hQ' r) _
    _ = r := by rw [← mul_assoc, ENNReal.inv_mul_cancel hB0 hBt, one_mul]

/-- V97's continuous mixed estimate now takes finite-exponent eLpNorm
upper bounds instead of separate moment hypotheses. It applies to a.e.
strongly measurable global representatives even when they are not in
Lp on the whole line. -/
theorem v98_local_finite_exponents (L : V41Lattice) (I : V41Cell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : V41Admissible L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (p A : Fin 4 → ℝ) (hp : ∀ j, 1 ≤ p j)
    (hs : ∑ j, (p j)⁻¹ ≤ 2) (hA : ∀ j, 0 < A j)
    (hf : ∀ j, AEStronglyMeasurable (f j) volume)
    (hn : ∀ j, v41LocalNorm L I (ENNReal.ofReal (p j)) (f j) ≤ ENNReal.ofReal (A j)) :
    v41AbsoluteLocalForm (L.scale I.1) w f ≤
      48 * ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) * ENNReal.ofReal (∏ j, A j) := by
  let g : Fin 4 → ℝ → ℂ := fun j => (hf j).mk (f j)
  have hg (j : Fin 4) : Measurable (g j) := (hf j).stronglyMeasurable_mk.measurable
  have he (j : Fin 4) : f j =ᵐ[volume] g j := (hf j).ae_eq_mk
  have hng (j : Fin 4) : v41LocalNorm L I (ENNReal.ofReal (p j)) (g j) ≤ ENNReal.ofReal (A j) := by
    have hh : v41LocalNorm L I (ENNReal.ofReal (p j)) (f j) =
        v41LocalNorm L I (ENNReal.ofReal (p j)) (g j) :=
      eLpNorm_congr_ae (v98_cell_congr_ae L I _ _ (he j))
    rw [← hh]
    exact hn j
  have hp' (j : Fin 4) : 0 < p j := lt_of_lt_of_le zero_lt_one (hp j)
  rw [v98_absolute_congr_ae _ w f g he]
  apply v97_local_mixed_moments L I c0 C0 hc w hw g (fun j => (p j)⁻¹) A hg
  · intro j
    exact ⟨inv_nonneg.mpr (hp' j).le, inv_le_one_of_one_le₀ (hp j)⟩
  · exact hs
  · exact hA
  · intro j _
    simpa only [inv_inv] using v98_moment_of_norm_le L I (p j) (A j) (hp' j) (hA j) (g j) (hg j) (hng j)
  · intro j hj
    exact False.elim ((inv_ne_zero (hp' j).ne') hj)

/-- For positive finite local norms, the exact product of norms can be
used directly, without enlarging them. Zero/infinite norms and essential
L∞ endpoints still need a separate case analysis. -/
theorem v98_local_positive_finite_norms (L : V41Lattice) (I : V41Cell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : V41Admissible L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (p : Fin 4 → ℝ) (hp : ∀ j, 1 ≤ p j) (hs : ∑ j, (p j)⁻¹ ≤ 2)
    (hf : ∀ j, AEStronglyMeasurable (f j) volume)
    (hzero : ∀ j, v41LocalNorm L I (ENNReal.ofReal (p j)) (f j) ≠ 0)
    (htop : ∀ j, v41LocalNorm L I (ENNReal.ofReal (p j)) (f j) ≠ ⊤) :
    v41AbsoluteLocalForm (L.scale I.1) w f ≤
      48 * ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) *
        ∏ j, v41LocalNorm L I (ENNReal.ofReal (p j)) (f j) := by
  let N := fun j : Fin 4 => v41LocalNorm L I (ENNReal.ofReal (p j)) (f j)
  let A := fun j : Fin 4 => (N j).toReal
  have hA (j : Fin 4) : 0 < A j := ENNReal.toReal_pos (hzero j) (htop j)
  have hAn (j : Fin 4) : ENNReal.ofReal (A j) = N j := ENNReal.ofReal_toReal (htop j)
  have h := v98_local_finite_exponents L I c0 C0 hc w hw f p A hp hs hA hf
    (fun j => le_of_eq (hAn j).symm)
  have hprod : ENNReal.ofReal (∏ j, A j) = ∏ j, N j := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rw [ENNReal.ofReal_mul (hA 0).le, ENNReal.ofReal_mul (hA 1).le,
      ENNReal.ofReal_mul (hA 2).le]
    simp only [hAn]
  rw [hprod] at h
  exact h

end OpenAI086.Native
#print axioms OpenAI086.Native.v98_local_finite_exponents
#print axioms OpenAI086.Native.v98_local_positive_finite_norms

/-! V99: close the scalar statement at the extended-real interface.
These declarations are source candidates; the pinned compiler is required
before claiming Lemma 2.1 is verified. -/
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- Normalization does not change the null sets of the restricted measure. -/
theorem v99_ae_restrict_of_cell (L : V41Lattice) (I : V41Cell) (P : ℝ → Prop)
    (h : ∀ᵐ x ∂cellMeasure L I, P x) :
    ∀ᵐ x ∂volume.restrict (v41Interval L I), P x := by
  change ∀ᵐ x ∂((ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (v41Interval L I)), P x at h
  rw [ae_iff, Measure.smul_apply, smul_eq_mul] at h
  rw [ae_iff]
  exact (mul_eq_zero.mp h).resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

/-- An a.e. equality on the normalized cell is sufficient for the
actual kernel integral, since the kernel is supported in that cell in
all four progression coordinates. -/
theorem v99_absolute_congr_cell (L : V41Lattice) (I : V41Cell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : V41Admissible L I c0 C0 w) (f g : Fin 4 → ℝ → ℂ)
    (he : ∀ j, f j =ᵐ[cellMeasure L I] g j) :
    v41AbsoluteLocalForm (L.scale I.1) w f = v41AbsoluteLocalForm (L.scale I.1) w g := by
  have hglobal (j : Fin 4) : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ v41Interval L I → f j x = g j x := by
    have h := v99_ae_restrict_of_cell L I (fun x => f j x = g j x) (he j)
    first
    | exact (ae_restrict_iff' measurableSet_Ico).mp h
    | exact (ae_restrict_iff measurableSet_Ico).mp h
    | exact?
  have hp (j : Fin 4) : ∀ᵐ z : ℝ × ℝ ∂volume,
      progressionCoordinate z.1 z.2 j ∈ v41Interval L I →
      f j (progressionCoordinate z.1 z.2 j) = g j (progressionCoordinate z.1 z.2 j) :=
    (progression_quasi_preserving j).ae (hglobal j)
  unfold v41AbsoluteLocalForm
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr hp] with z hz
  by_cases h : w z.1 z.2 = 0
  · simp [h]
  · have hh (j : Fin 4) := hz j (kernel_support L I c0 C0 hc w hw z.1 z.2 h j)
    simp_rw [hh]

/-- For a finite essential supremum bound, clipping the measurable
representative changes it only on a normalized-cell null set. -/
theorem v99_esssup_clip (L : V41Lattice) (I : V41Cell) (g : ℝ → ℂ)
    (hg : Measurable g) (A : ℝ) (hA : 0 ≤ A)
    (h : v41LocalNorm L I ⊤ g ≤ ENNReal.ofReal A) :
    ∃ k : ℝ → ℂ, Measurable k ∧ g =ᵐ[cellMeasure L I] k ∧ ∀ x, ‖k x‖ ≤ A := by
  let k : ℝ → ℂ := fun x => if ‖g x‖ ≤ A then g x else 0
  have hm : Measurable k := by
    apply Measurable.ite (measurableSet_le hg.norm measurable_const) hg measurable_const
  have he : ∀ᵐ x ∂cellMeasure L I, ‖g x‖ₑ ≤ ENNReal.ofReal A := by
    have hh : ∀ᵐ x ∂cellMeasure L I, ‖g x‖ₑ ≤ v41LocalNorm L I ⊤ g := by
      unfold v41LocalNorm
      rw [eLpNorm_exponent_top]
      first | exact ae_le_eLpNormEssSup | exact ae_le_eLpNormEssSup g | exact?
    exact hh.mono (fun x hx => hx.trans h)
  refine ⟨k, hm, ?_, ?_⟩
  · filter_upwards [he] with x hx
    have hx' : ‖g x‖ ≤ A := by
      rw [← ofReal_norm] at hx
      exact (ENNReal.ofReal_le_ofReal_iff hA).mp hx
    simp [k, hx']
  · intro x
    by_cases hx : ‖g x‖ ≤ A <;> simp [k, hx, hA]

/-- Positive finite norm upper bounds, with arbitrary mixtures of finite
exponents and infinity. Reciprocal exponents are the original ENNReal
reciprocals, converted to real numbers only after proving finiteness. -/
theorem v99_local_mixed_upper (L : V41Lattice) (I : V41Cell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : V41Admissible L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (p : Fin 4 → ℝ≥0∞) (A : Fin 4 → ℝ) (hp : ∀ j, 1 ≤ p j)
    (hs : ∑ j, (p j)⁻¹ ≤ 2) (hA : ∀ j, 0 < A j)
    (hf : ∀ j, AEStronglyMeasurable (f j) volume)
    (hn : ∀ j, v41LocalNorm L I (p j) (f j) ≤ ENNReal.ofReal (A j)) :
    v41AbsoluteLocalForm (L.scale I.1) w f ≤
      48 * ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) * ENNReal.ofReal (∏ j, A j) := by
  classical
  let g : Fin 4 → ℝ → ℂ := fun j => (hf j).mk (f j)
  have hg (j : Fin 4) : Measurable (g j) := (hf j).stronglyMeasurable_mk.measurable
  have he (j : Fin 4) : f j =ᵐ[cellMeasure L I] g j :=
    v98_cell_congr_ae L I _ _ (hf j).ae_eq_mk
  have hng (j : Fin 4) : v41LocalNorm L I (p j) (g j) ≤ ENNReal.ofReal (A j) := by
    have hh : v41LocalNorm L I (p j) (f j) = v41LocalNorm L I (p j) (g j) :=
      eLpNorm_congr_ae (he j)
    rw [← hh]
    exact hn j
  have hex (j : Fin 4) : ∃ k : ℝ → ℂ, Measurable k ∧ g j =ᵐ[cellMeasure L I] k ∧
      (p j = ⊤ → ∀ x, ‖k x‖ ≤ A j) := by
    by_cases h : p j = ⊤
    · obtain ⟨k, hk, heq, hb⟩ := v99_esssup_clip L I (g j) (hg j) (A j) (hA j).le
        (by simpa [h] using hng j)
      exact ⟨k, hk, heq, fun _ => hb⟩
    · exact ⟨g j, hg j, Filter.EventuallyEq.rfl, fun ht => False.elim (h ht)⟩
  choose k hk hek hkinf using hex
  have hnk (j : Fin 4) : v41LocalNorm L I (p j) (k j) ≤ ENNReal.ofReal (A j) := by
    have hh : v41LocalNorm L I (p j) (g j) = v41LocalNorm L I (p j) (k j) :=
      eLpNorm_congr_ae (hek j)
    rw [← hh]
    exact hng j
  let a : Fin 4 → ℝ := fun j => ((p j)⁻¹).toReal
  have hp0 (j : Fin 4) : p j ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hp j))
  have hrec (j : Fin 4) : (p j)⁻¹ ≤ 1 := by
    simpa using (ENNReal.inv_le_inv.mpr (hp j))
  have hrecfin (j : Fin 4) : (p j)⁻¹ ≠ ⊤ := ne_of_lt ((hrec j).trans_lt (by norm_num))
  have ha (j : Fin 4) : 0 ≤ a j ∧ a j ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa [a] using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ⊤) (hrec j)
  have hsum : ∑ j, a j ≤ 2 := by
    have hh := ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hs
    rw [ENNReal.toReal_sum (fun j _ => hrecfin j)] at hh
    simpa [a] using hh
  have hzero (j : Fin 4) : a j = 0 ↔ p j = ⊤ := by
    change ((p j)⁻¹).toReal = 0 ↔ _
    rw [ENNReal.toReal_eq_zero_iff]
    simp [hrecfin j]
  rw [v99_absolute_congr_cell L I c0 C0 hc w hw f k (fun j => (he j).trans (hek j))]
  apply v97_local_mixed_moments L I c0 C0 hc w hw k a A hk ha hsum hA
  · intro j hj
    have ht : p j ≠ ⊤ := fun h => (ne_of_gt hj) ((hzero j).2 h)
    have heq : ENNReal.ofReal ((p j).toReal) = p j := ENNReal.ofReal_toReal ht
    have hp' : 0 < (p j).toReal := ENNReal.toReal_pos (hp0 j) ht
    have ha' : (a j)⁻¹ = (p j).toReal := by simp [a, ENNReal.toReal_inv]
    rw [ha']
    apply v98_moment_of_norm_le L I (p j).toReal (A j) hp' (hA j) (k j) (hk j)
    simpa [heq] using hnk j
  · intro j hj x _
    exact hkinf j ((hzero j).1 hj) x

/-- A zero local norm kills the original integral, including when other
slots have infinite norms. This avoids treating zero times infinity as
an indeterminate quantity. -/
theorem v99_local_zero_norm (L : V41Lattice) (I : V41Cell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : V41Admissible L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (j : Fin 4) (p : ℝ≥0∞) (hp : p ≠ 0)
    (hf : AEStronglyMeasurable (f j) volume)
    (hz : v41LocalNorm L I p (f j) = 0) :
    v41AbsoluteLocalForm (L.scale I.1) w f = 0 := by
  classical
  have hm : AEStronglyMeasurable (f j) (cellMeasure L I) := by
    first | exact (hf.restrict).smul_measure | exact?
  have hzero : f j =ᵐ[cellMeasure L I] (0 : ℝ → ℂ) := by
    unfold v41LocalNorm at hz
    first
    | exact (eLpNorm_eq_zero_iff hm hp).mp hz
    | exact (eLpNorm_eq_zero_iff hp hm).mp hz
    | exact?
  let g : Fin 4 → ℝ → ℂ := fun i => if i = j then 0 else f i
  have hg (i : Fin 4) : f i =ᵐ[cellMeasure L I] g i := by
    by_cases h : i = j
    · subst i
      simpa [g] using hzero
    · simp [g,h]
  rw [v99_absolute_congr_cell L I c0 C0 hc w hw f g hg]
  unfold v41AbsoluteLocalForm
  have hpoint (z : ℝ × ℝ) : (∏ i : Fin 4, ‖g i (progressionCoordinate z.1 z.2 i)‖) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [g]
  simp [hpoint]

/-- Candidate for the exact scalar target in V41, without positive-finite
norm restrictions. Infinity is handled only after excluding zero slots. -/
theorem v99_lemma21_scalar (c0 C0 : ℝ) (hc : 0 < c0) : V41Lemma21Scalar c0 C0 := by
  classical
  let C : ℝ≥0∞ := max 1 (48 * ENNReal.ofReal (Real.rpow (2*C0) (2*C0)))
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    exact max_lt (by norm_num) (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))
  intro L I w f p hw hp hs hf
  let N : Fin 4 → ℝ≥0∞ := fun j => v41LocalNorm L I (p j) (f j)
  by_cases hz : ∃ j, N j = 0
  · obtain ⟨j,hj⟩ := hz
    rw [v99_local_zero_norm L I c0 C0 hc w hw f j (p j)
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (hp j))) (hf j) hj]
    exact zero_le _
  have hn0 (j : Fin 4) : N j ≠ 0 := fun h => hz ⟨j,h⟩
  by_cases ht : ∃ j, N j = ⊤
  · obtain ⟨j,hj⟩ := ht
    have hprod : (∏ i, N i) = ⊤ := by
      have hrest : (∏ i ∈ Finset.univ.erase j, N i) ≠ 0 := by
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn0 i)
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hj, ENNReal.mul_top hrest]
    have hc' : C ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    change _ ≤ C * (∏ i, N i)
    rw [hprod, ENNReal.mul_top hc']
    exact le_top
  have hnt (j : Fin 4) : N j ≠ ⊤ := fun h => ht ⟨j,h⟩
  let A : Fin 4 → ℝ := fun j => (N j).toReal
  have hA (j : Fin 4) : 0 < A j := ENNReal.toReal_pos (hn0 j) (hnt j)
  have hAn (j : Fin 4) : ENNReal.ofReal (A j) = N j := ENNReal.ofReal_toReal (hnt j)
  have hh := v99_local_mixed_upper L I c0 C0 hc w hw f p A hp hs hA hf
    (fun j => le_of_eq (hAn j).symm)
  have hprod : ENNReal.ofReal (∏ j, A j) = ∏ j, N j := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rw [ENNReal.ofReal_mul (hA 0).le, ENNReal.ofReal_mul (hA 1).le,
      ENNReal.ofReal_mul (hA 2).le]
    simp only [hAn]
  rw [hprod] at hh
  exact hh.trans (_root_.mul_le_mul_left (le_max_right _ _) _)

end OpenAI086.Native
#print axioms OpenAI086.Native.v99_lemma21_scalar

namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- The positive form only uses norms; the value spaces can differ by slot. -/
def v99VectorAbsoluteLocalForm {E : Fin 4 → Type*} [∀ j, NormedAddCommGroup (E j)]
    (r : ℝ) (w : ℝ → ℝ → ℂ) (f : (j : Fin 4) → ℝ → E j) : ℝ≥0∞ :=
  (ENNReal.ofReal r)⁻¹ ^ 2 * ∫⁻ z : ℝ × ℝ,
    ENNReal.ofReal (‖w z.1 z.2‖ * ∏ j : Fin 4, ‖f j (progressionCoordinate z.1 z.2 j)‖)

/-- Reduction to the scalar candidate by embedding each real norm into
ℂ. No coordinate, dimension or Hilbert structure is needed. -/
theorem v99_lemma21_vector {E : Fin 4 → Type*} [∀ j, NormedAddCommGroup (E j)]
    (c0 C0 : ℝ) (hc : 0 < c0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (L : V41Lattice) (I : V41Cell) (w : ℝ → ℝ → ℂ)
      (f : (j : Fin 4) → ℝ → E j) (p : Fin 4 → ℝ≥0∞),
      V41Admissible L I c0 C0 w → (∀ j, 1 ≤ p j) → (∑ j, (p j)⁻¹) ≤ 2 →
      (∀ j, AEStronglyMeasurable (f j) volume) →
      v99VectorAbsoluteLocalForm (L.scale I.1) w f ≤
        C * ∏ j, eLpNorm (f j) (p j) (cellMeasure L I) := by
  obtain ⟨C,hC,hscalar⟩ := v99_lemma21_scalar c0 C0 hc
  refine ⟨C,hC,?_⟩
  intro L I w f p hw hp hs hf
  let g : Fin 4 → ℝ → ℂ := fun j x => (‖f j x‖ : ℂ)
  have hg (j : Fin 4) : AEStronglyMeasurable (g j) volume := by
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hf j).norm
  have hnorm (j : Fin 4) (x : ℝ) : ‖g j x‖ = ‖f j x‖ := by
    simp [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have heq (j : Fin 4) : v41LocalNorm L I (p j) (g j) =
      eLpNorm (f j) (p j) (cellMeasure L I) := by
    unfold v41LocalNorm
    first
    | exact eLpNorm_congr_norm (hnorm j)
    | exact eLpNorm_congr_norm_ae ((hg j).restrict.smul_measure _) ((hf j).restrict.smul_measure _) (Filter.Eventually.of_forall (hnorm j))
    | apply eLpNorm_congr_enorm; filter_upwards [] with x; rw [← ofReal_norm, ← ofReal_norm, hnorm]
    | exact?
  have h := hscalar L I w g p hw hp hs hg
  simp_rw [heq] at h
  unfold v41AbsoluteLocalForm at h
  simp_rw [hnorm] at h
  exact h

end OpenAI086.Native
#print axioms OpenAI086.Native.v99_lemma21_vector
