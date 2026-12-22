import OpenAI086.Native.LocalQ

/-! V97, Lemma 2.1: actual nonadjacent progression coordinates and a
mixed-exponent positive-form argument. Unlike interpolation of a finite
proxy, the argument uses the two-dimensional Lebesgue integral. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- The exact determinant factor for any distinct pair of real slopes. -/
theorem v97_pair_integral (a b : ℝ) (hab : a ≠ b) (F G : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ z : ℝ × ℝ, F (z.1+a*z.2)*G (z.1+b*z.2)) =
      ENNReal.ofReal |(b-a)⁻¹| * ((∫⁻ u, F u)*(∫⁻ v, G v)) := by
  let d := b-a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hm : Measurable (fun z : ℝ × ℝ => F (z.1+a*z.2)*G (z.1+b*z.2)) :=
    (hF.comp (by fun_prop)).mul (hG.comp (by fun_prop))
  have hm' : Measurable (fun z : ℝ × ℝ => F z.1*G (z.1+d*z.2)) :=
    (hF.comp measurable_fst).mul (hG.comp (by fun_prop))
  have hs (t : ℝ) : (∫⁻ x, F (x+a*t)*G (x+b*t)) = ∫⁻ u, F u*G (u+d*t) := by
    calc
      _ = ∫⁻ x, (fun u => F u*G (u+d*t)) (x+a*t) := by
        apply lintegral_congr
        intro x
        congr 1
        congr 1
        dsimp [d]
        ring
      _ = _ := lintegral_add_right_eq_self _ _
  have ht (u : ℝ) : (∫⁻ t, G (u+d*t)) = ENNReal.ofReal |d⁻¹| * ∫⁻ v, G v := by
    let H : ℝ → ℝ≥0∞ := fun x => G (u+x)
    have hH : Measurable H := hG.comp (by fun_prop)
    calc
      _ = ∫⁻ x, H x ∂Measure.map (fun t : ℝ => d*t) volume := by
        rw [lintegral_map hH (by fun_prop : Measurable (fun t : ℝ => d*t))]
        rfl
      _ = ENNReal.ofReal |d⁻¹| * ∫⁻ x, H x := by
        rw [Real.map_volume_mul_left hd, lintegral_smul_measure, smul_eq_mul]
      _ = _ := by
        congr 1
        simpa [H, add_comm u] using (lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) G u)
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  calc
    _ = ∫⁻ t, ∫⁻ x, F (x+a*t)*G (x+b*t) := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t, ∫⁻ u, F u*G (u+d*t) := lintegral_congr hs
    _ = ∫⁻ u, ∫⁻ t, F u*G (u+d*t) := (lintegral_lintegral_swap hm'.aemeasurable).symm
    _ = ∫⁻ u, F u*(ENNReal.ofReal |d⁻¹| * ∫⁻ v, G v) := by
      apply lintegral_congr
      intro u
      rw [lintegral_const_mul _ (hG.comp (by fun_prop)), ht]
    _ = _ := by rw [lintegral_mul_const _ hF]; ac_rfl

/-- Integer progression slopes give a contraction at all six pair endpoints. -/
theorem v97_fin4_pair_le (i j : Fin 4) (hij : i ≠ j) (F G : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ z : ℝ × ℝ, F (progressionCoordinate z.1 z.2 i)*G (progressionCoordinate z.1 z.2 j)) ≤
      (∫⁻ x, F x)*(∫⁻ x, G x) := by
  have hd : (i.val : ℝ) ≠ (j.val : ℝ) := by
    intro he
    apply hij
    apply Fin.ext
    exact_mod_cast he
  unfold progressionCoordinate
  rw [v97_pair_integral _ _ hd F G hF hG]
  have hdist : 1 ≤ |(j.val : ℝ)-(i.val : ℝ)| := by
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at *
  have hinv : |((j.val : ℝ)-(i.val : ℝ))⁻¹| ≤ 1 := by
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ hdist
  calc
    _ ≤ 1 * ((∫⁻ x, F x)*(∫⁻ x, G x)) :=
      _root_.mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hinv) _
    _ = _ := one_mul _

/-- Full reciprocal-exponent polytope, pointwise. For positive quantities
at least one, the weighted product is at most the product of the two
largest quantities. The proof uses logarithms and the bound on total
weight, and works also for zero reciprocal exponents. -/
theorem v97_two_largest (u a : Fin 4 → ℝ)
    (hu : ∀ i, 1 ≤ u i) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hs : ∑ i, a i ≤ 2) :
    ∃ i j : Fin 4, i ≠ j ∧ (∏ k, (u k) ^ (a k)) ≤ u i*u j := by
  classical
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) u Finset.univ_nonempty
  have hne : (Finset.univ.erase i : Finset (Fin 4)).Nonempty := by
    apply Finset.card_pos.mp
    simp
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.univ.erase i) u hne
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hlog (k : Fin 4) : 0 ≤ Real.log (u k) := Real.log_nonneg (hu k)
  have hp (k : Fin 4) : 0 < u k := lt_of_lt_of_le zero_lt_one (hu k)
  have hjiLog : Real.log (u j) ≤ Real.log (u i) :=
    Real.strictMonoOn_log.monotoneOn (hp j) (hp i) (himax j (Finset.mem_univ j))
  have hrest : (∑ k ∈ Finset.univ.erase i, Real.log (u k)*a k) ≤
      Real.log (u j)*(∑ k ∈ Finset.univ.erase i, a k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right
      (Real.strictMonoOn_log.monotoneOn (hp k) (hp j) (hjmax k hk)) (ha k).1
  have hsum : (∑ k ∈ Finset.univ.erase i, a k) + a i = ∑ k, a k :=
    Finset.sum_erase_add _ _ hi
  have hsplit : (∑ k ∈ Finset.univ.erase i, Real.log (u k)*a k) + Real.log (u i)*a i =
      ∑ k, Real.log (u k)*a k := Finset.sum_erase_add _ _ hi
  have htotal : (∑ k, Real.log (u k)*a k) ≤ Real.log (u i)+Real.log (u j) := by
    have h1 := mul_le_mul_of_nonneg_left (show (∑ k ∈ Finset.univ.erase i, a k) ≤ 2-a i by linarith) (hlog j)
    have h2 := mul_nonneg (sub_nonneg.mpr hjiLog) (sub_nonneg.mpr (ha i).2)
    nlinarith
  refine ⟨i,j,hji.symm,?_⟩
  calc
    (∏ k, (u k) ^ (a k)) = ∏ k, Real.exp (Real.log (u k)*a k) :=
      Finset.prod_congr rfl (fun k _ => Real.rpow_def_of_pos (hp k) (a k))
    _ = Real.exp (∑ k, Real.log (u k)*a k) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log (u i)+Real.log (u j)) := Real.exp_le_exp.mpr htotal
    _ = u i*u j := by rw [Real.exp_add, Real.exp_log (hp i), Real.exp_log (hp j)]

/-- All exponent weights in the full polytope, on the actual admissible
kernel. The functions g are normalized positive densities (at least one),
with local integral at most 2r; the input norms are bounded pointwise
by A_j g_j^(a_j). This is a direct positive-form proof, not an assumed
interpolation inequality. The eLpNorm normalization bridge, particularly
zero/infinite norms and a.e. representatives, is still separate. -/
theorem v97_local_mixed_density (L : V41Lattice) (I : V41Cell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : V41Admissible L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (g : Fin 4 → ℝ → ℝ) (a A : Fin 4 → ℝ)
    (hg : ∀ j, Measurable (g j)) (hpos : ∀ j x, 1 ≤ g j x)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hs : ∑ j, a j ≤ 2)
    (hA : ∀ j, 0 ≤ A j)
    (hdom : ∀ j x, x ∈ v41Interval L I → ‖f j x‖ ≤ A j * (g j x)^(a j))
    (hmass : ∀ j, (∫⁻ x in v41Interval L I, ENNReal.ofReal (g j x)) ≤
      2 * ENNReal.ofReal (L.scale I.1)) :
    v41AbsoluteLocalForm (L.scale I.1) w f ≤
      48 * ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) * ENNReal.ofReal (∏ j, A j) := by
  classical
  let r : ℝ≥0∞ := ENNReal.ofReal (L.scale I.1)
  let D : ℝ≥0∞ := ENNReal.ofReal (Real.rpow (2*C0) (2*C0))
  let M : ℝ≥0∞ := ENNReal.ofReal (∏ j, A j)
  let P : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun ij => ij.1 ≠ ij.2)
  let G : Fin 4 → ℝ → ℝ≥0∞ := fun j =>
    (v41Interval L I).indicator (fun x => ENNReal.ofReal (g j x))
  let B : (Fin 4 × Fin 4) → (ℝ × ℝ) → ℝ≥0∞ := fun ij z =>
    G ij.1 (progressionCoordinate z.1 z.2 ij.1) *
      G ij.2 (progressionCoordinate z.1 z.2 ij.2)
  have hG (j : Fin 4) : Measurable (G j) :=
    (ENNReal.measurable_ofReal.comp (hg j)).indicator measurableSet_Ico
  have hB (ij : Fin 4 × Fin 4) : Measurable (B ij) :=
    ((hG ij.1).comp (by unfold progressionCoordinate; fun_prop)).mul
      ((hG ij.2).comp (by unfold progressionCoordinate; fun_prop))
  have hmass' (j : Fin 4) : (∫⁻ x, G j x) ≤ 2*r := by
    unfold G
    rw [lintegral_indicator measurableSet_Ico]
    exact hmass j
  have hpair (ij : Fin 4 × Fin 4) (hij : ij ∈ P) :
      (∫⁻ z : ℝ × ℝ, B ij z) ≤ (2*r)^2 := by
    have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    exact (v97_fin4_pair_le ij.1 ij.2 hne _ _ (hG _) (hG _)).trans
      (by rw [pow_two]; exact mul_le_mul' (hmass' _) (hmass' _))
  have hpoint (z : ℝ × ℝ) :
      ENNReal.ofReal (‖w z.1 z.2‖ * ∏ j : Fin 4, ‖f j (progressionCoordinate z.1 z.2 j)‖) ≤
        D*M*(∑ ij ∈ P, B ij z) := by
    by_cases hz : w z.1 z.2 = 0
    · simp [hz]
    · let u : Fin 4 → ℝ := fun j => g j (progressionCoordinate z.1 z.2 j)
      have hloc (j : Fin 4) := kernel_support L I c0 C0 hc w hw z.1 z.2 hz j
      obtain ⟨i,j,hij,hmax⟩ := v97_two_largest u a (fun k => hpos _ _) ha hs
      have hprod : (∏ k : Fin 4, ‖f k (progressionCoordinate z.1 z.2 k)‖) ≤
          (∏ k, A k)*(u i*u j) := by
        calc
          _ ≤ ∏ k, A k * (u k)^(a k) := Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
            (fun k _ => hdom k _ (hloc k))
          _ = (∏ k, A k)*(∏ k, (u k)^(a k)) := Finset.prod_mul_distrib
          _ ≤ _ := mul_le_mul_of_nonneg_left hmax (Finset.prod_nonneg (fun k _ => hA k))
      have hnorm : ‖w z.1 z.2‖ * (∏ k : Fin 4, ‖f k (progressionCoordinate z.1 z.2 k)‖) ≤
          Real.rpow (2*C0) (2*C0) * ((∏ k, A k)*(u i*u j)) :=
        mul_le_mul (kernel_bound L I c0 C0 w hw z.1 z.2) hprod
          (Finset.prod_nonneg (fun k _ => norm_nonneg _)) ((norm_nonneg (w z.1 z.2)).trans (kernel_bound L I c0 C0 w hw z.1 z.2))
      -- The nonnegative constant follows from the kernel bound, without a
      -- separate restriction on C0. Use it to expand ofReal of products.
      have hD0 : 0 ≤ Real.rpow (2*C0) (2*C0) :=
        (norm_nonneg (w z.1 z.2)).trans (kernel_bound L I c0 C0 w hw z.1 z.2)
      have hM0 : 0 ≤ ∏ k, A k := Finset.prod_nonneg (fun k _ => hA k)
      have hterm : B (i,j) z = ENNReal.ofReal (u i*u j) := by
        simp only [B, G, Set.indicator_of_mem (hloc i), Set.indicator_of_mem (hloc j)]
        rw [ENNReal.ofReal_mul (le_trans zero_le_one (hpos i _))]
      have hp : (i,j) ∈ P := by simp [P, hij]
      calc
        _ ≤ ENNReal.ofReal (Real.rpow (2*C0) (2*C0) * ((∏ k, A k)*(u i*u j))) :=
          ENNReal.ofReal_le_ofReal hnorm
        _ = D*M*B (i,j) z := by
          rw [ENNReal.ofReal_mul hD0, ENNReal.ofReal_mul hM0, hterm]
          dsimp [D,M]
          ac_rfl
        _ ≤ _ := _root_.mul_le_mul_right (Finset.single_le_sum (fun k _ => zero_le (B k z)) hp) _
  have hcount : P.card = 12 := by
    dsimp [P]
    decide
  have hDfin : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMfin : M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr0 : r ≠ 0 := (ENNReal.ofReal_pos.mpr (L.scale_pos I.1)).ne'
  have hrfin : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum : (∫⁻ z : ℝ × ℝ, ∑ ij ∈ P, B ij z) ≤ 48*r^2 := by
    rw [lintegral_finsetSum _ (fun ij _ => (hB ij).aemeasurable)]
    calc
      _ ≤ ∑ _ij ∈ P, (2*r)^2 := Finset.sum_le_sum hpair
      _ = _ := by simp [hcount, pow_two, mul_assoc]; ring
  have hcancel : r⁻¹^2 * r^2 = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel hr0 hrfin, one_pow]
  unfold v41AbsoluteLocalForm
  change r⁻¹^2 * _ ≤ 48*D*M
  calc
    _ ≤ r⁻¹^2 * ∫⁻ z : ℝ × ℝ, D*M*(∑ ij ∈ P, B ij z) :=
      _root_.mul_le_mul_right (lintegral_mono hpoint) _
    _ = r⁻¹^2 * (D*M*(∫⁻ z : ℝ × ℝ, ∑ ij ∈ P, B ij z)) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hDfin hMfin)]
    _ ≤ r⁻¹^2 * (D*M*(48*r^2)) := _root_.mul_le_mul_right (_root_.mul_le_mul_right hsum _) _
    _ = 48*D*M := by
      calc
        _ = (48*D*M)*(r⁻¹^2*r^2) := by ac_rfl
        _ = _ := by rw [hcancel, mul_one]

/-- Construct the densities from the actual input norms. For a positive
reciprocal a_j the moment hypothesis is precisely the local L^{1/a_j}
normalization with upper bound A_j; at a_j=0 it is the L∞ pointwise
normalization. This version treats measurable inputs and positive norm
upper bounds. Passing from essential norms and arbitrary representatives
is not claimed by this declaration. -/
theorem v97_local_mixed_moments (L : V41Lattice) (I : V41Cell)
    (c0 C0 : ℝ) (hc : 0 < c0) (w : ℝ → ℝ → ℂ)
    (hw : V41Admissible L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (a A : Fin 4 → ℝ) (hf : ∀ j, Measurable (f j))
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hs : ∑ j, a j ≤ 2)
    (hA : ∀ j, 0 < A j)
    (hm : ∀ j, 0 < a j →
      (∫⁻ x in v41Interval L I, ENNReal.ofReal ((‖f j x‖ / A j)^((a j)⁻¹))) ≤
        ENNReal.ofReal (L.scale I.1))
    (hinfty : ∀ j, a j = 0 → ∀ x ∈ v41Interval L I, ‖f j x‖ ≤ A j) :
    v41AbsoluteLocalForm (L.scale I.1) w f ≤
      48 * ENNReal.ofReal (Real.rpow (2*C0) (2*C0)) * ENNReal.ofReal (∏ j, A j) := by
  let g : Fin 4 → ℝ → ℝ := fun j x =>
    if a j = 0 then 1 else max 1 ((‖f j x‖ / A j)^((a j)⁻¹))
  apply v97_local_mixed_density L I c0 C0 hc w hw f g a A
  · intro j
    by_cases h : a j = 0
    · simp [g,h]
    · have hq : Measurable (fun x => (‖f j x‖ / A j)^((a j)⁻¹)) :=
        ((hf j).norm.div_const (A j)).rpow measurable_const
      simpa only [g,h,if_false] using measurable_const.max hq
  · intro j x
    by_cases h : a j = 0 <;> simp [g,h]
  · exact ha
  · exact hs
  · exact fun j => (hA j).le
  · intro j x hx
    by_cases h : a j = 0
    · simpa [g,h] using hinfty j h x hx
    · have hp : 0 < a j := lt_of_le_of_ne (ha j).1 (Ne.symm h)
      have hbase : 0 ≤ ‖f j x‖ / A j := div_nonneg (norm_nonneg _) (hA j).le
      have hg : (‖f j x‖ / A j)^((a j)⁻¹) ≤ g j x := by simp [g,h]
      have hr : ‖f j x‖ / A j ≤ (g j x)^(a j) := by
        calc
          _ = ((‖f j x‖ / A j)^((a j)⁻¹))^(a j) := by
            rw [← Real.rpow_mul hbase, inv_mul_cancel₀ h, Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hg hp.le
      simpa only [mul_comm] using (div_le_iff₀ (hA j)).mp hr
  · intro j
    let r := ENNReal.ofReal (L.scale I.1)
    have hconst : (∫⁻ _x in v41Interval L I, (1:ℝ≥0∞)) = r := by
      simp [r, cell_volume, measurableSet_Ico]
    by_cases h : a j = 0
    · simp only [g,h,if_true,ENNReal.ofReal_one]
      rw [hconst]
      calc
        r = 1*r := (one_mul r).symm
        _ ≤ 2*r := _root_.mul_le_mul_left (by norm_num) r
    · have hp : 0 < a j := lt_of_le_of_ne (ha j).1 (Ne.symm h)
      let Q : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((‖f j x‖ / A j)^((a j)⁻¹))
      have hpoint (x : ℝ) : ENNReal.ofReal (g j x) ≤ 1 + Q x := by
        have hq : 0 ≤ (‖f j x‖ / A j)^((a j)⁻¹) :=
          Real.rpow_nonneg (div_nonneg (norm_nonneg _) (hA j).le) _
        have hh : max 1 ((‖f j x‖ / A j)^((a j)⁻¹)) ≤
            1 + (‖f j x‖ / A j)^((a j)⁻¹) := max_le (by linarith) (by linarith)
        simpa [g,h,Q,ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1) hq] using
          ENNReal.ofReal_le_ofReal hh
      calc
        _ ≤ ∫⁻ x in v41Interval L I, 1 + Q x := lintegral_mono hpoint
        _ = (∫⁻ _x in v41Interval L I, (1:ℝ≥0∞)) + ∫⁻ x in v41Interval L I, Q x := by
          rw [lintegral_add_left measurable_const]
        _ ≤ r+r := add_le_add (le_of_eq hconst) (hm j hp)
        _ = _ := by rw [two_mul]

end OpenAI086.Native
#print axioms OpenAI086.Native.v97_pair_integral
#print axioms OpenAI086.Native.v97_fin4_pair_le
#print axioms OpenAI086.Native.v97_two_largest

#print axioms OpenAI086.Native.v97_local_mixed_density

#print axioms OpenAI086.Native.v97_local_mixed_moments
