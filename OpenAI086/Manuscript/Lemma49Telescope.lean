import OpenAI086.Manuscript.Lemma48Triangle

/-!
# Lemma 4.9, first step (p. 23): the eight-factor telescoping bound in `L¹`

The proof of Lemma 4.9 compares cube averages of two functions bounded by one:
"telescoping the eight-factor product bounds the difference of their continuous cube averages
by `8 ‖g − b‖_{L¹(T₁₆)}`". This file proves that bound on any abelian group with a
translation-invariant probability measure, and on `T₁₆`.

* `norm_prod_sub_prod_le` — `|∏ a_i − ∏ b_i| ≤ ∑ |a_i − b_i|` when all `|a_i|, |b_i| ≤ 1`.
* `lintegral_vertex` — `∫ F(x + s(w)) dμ(x) dν(w) = ∫ F dμ` (translation invariance).
* `gowers8_L1_lipschitz` — `|‖g‖_U⁸ − ‖b‖_U⁸| ≤ 8 ‖g − b‖₁`.
-/

namespace OpenAI086.Manuscript.Telescope

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

/-- **Telescoping a product of numbers bounded by one.** -/
theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  revert ha hb
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert i s hi ih =>
    intro ha hb
    have ha' : ∀ j ∈ s, ‖a j‖ ≤ 1 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hb' : ∀ j ∈ s, ‖b j‖ ≤ 1 := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    have hpb : ‖∏ j ∈ s, b j‖ ≤ 1 := by
      rw [Complex.norm_prod]
      exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) hb'
    rw [e]
    calc ‖a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j‖
        ≤ ‖a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)‖ + ‖(a i - b i) * ∏ j ∈ s, b j‖ :=
          norm_add_le _ _
      _ ≤ ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ + ‖a i - b i‖ := by
          refine add_le_add ?_ ?_
          · rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (ha i (Finset.mem_insert_self i s))
          · rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) hpb
      _ ≤ ∑ j ∈ s, ‖a j - b j‖ + ‖a i - b i‖ := add_le_add (ih ha' hb') le_rfl
      _ = ‖a i - b i‖ + ∑ j ∈ s, ‖a j - b j‖ := add_comm _ _

theorem norm_iterate_conj (n : ℕ) (u : ℂ) : ‖(⇑(starRingEnd ℂ))^[n] u‖ = ‖u‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Complex.norm_conj, ih]

theorem norm_cj (ω : Fin 2 × Fin 2 × Fin 2) (u : ℂ) : ‖Cube.cj ω u‖ = ‖u‖ :=
  norm_iterate_conj _ u

theorem cj_sub (ω : Fin 2 × Fin 2 × Fin 2) (u v : ℂ) :
    Cube.cj ω u - Cube.cj ω v = Cube.cj ω (u - v) := by
  have h := Cube.cj_add ω (u - v) v
  rw [sub_add_cancel] at h
  rw [h]
  ring

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G]

/-- **A vertex is a translate of the base point**: `∫ F(x + s(w)) = ∫ F`. -/
theorem lintegral_vertex (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant] {W : Type*}
    [MeasurableSpace W] (ν : Measure W) [IsProbabilityMeasure ν] {F : G → ℝ≥0∞}
    (hF : Measurable F) {s : W → G} (hs : Measurable s) :
    ∫⁻ z, F (z.1 + s z.2) ∂(μ.prod ν) = ∫⁻ x, F x ∂μ := by
  rw [lintegral_prod_symm _ (hF.comp (measurable_fst.add (hs.comp measurable_snd))).aemeasurable]
  have inner : ∀ w, ∫⁻ x, F (x + s w) ∂μ = ∫⁻ x, F x ∂μ := fun w => by
    calc ∫⁻ x, F (x + s w) ∂μ = ∫⁻ x, F (s w + x) ∂μ :=
          lintegral_congr fun x => by rw [add_comm]
      _ = ∫⁻ x, F x ∂μ := lintegral_add_left_eq_self F (s w)
  simp only [inner, lintegral_const, measure_univ, mul_one]

theorem vtx_eq (ω : Fin 2 × Fin 2 × Fin 2) (z : G × G × G × G) :
    Cube.vtx ω z = z.1 + ((ω.1 : ℕ) • z.2.1 + (ω.2.1 : ℕ) • z.2.2.1 + (ω.2.2 : ℕ) • z.2.2.2) := by
  simp only [Cube.vtx, add_assoc]

/-- **The eight-factor telescoping bound**: `|‖g‖_U⁸ − ‖b‖_U⁸| ≤ 8 ‖g − b‖_{L¹}` for
measurable functions bounded by one. -/
theorem gowers8_L1_lipschitz (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (g b : G → ℂ) (hg : Measurable g) (hb : Measurable b) (hg1 : ∀ y, ‖g y‖ ≤ 1)
    (hb1 : ∀ y, ‖b y‖ ≤ 1) :
    ‖Cube.gowers8 μ g - Cube.gowers8 μ b‖ₑ ≤ 8 * ∫⁻ y, ‖g y - b y‖ₑ ∂μ := by
  have hT : ∀ f : G → ℂ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      Integrable (Cube.cubeTerm (fun _ _ _ => f)) (μ.prod (μ.prod (μ.prod μ))) :=
    fun f hf hf1 => Integrable.of_bound
      (Cube.cubeTerm_measurable _ fun _ _ _ => hf).aestronglyMeasurable 1
      (ae_of_all _ fun z =>
        (Cube.cubeTerm_bound _ zero_le_one (fun _ _ _ x => hf1 x) z).trans (by norm_num))
  have hsm : ∀ ω : Fin 2 × Fin 2 × Fin 2, Measurable fun w : G × G × G =>
      (ω.1 : ℕ) • w.1 + (ω.2.1 : ℕ) • w.2.1 + (ω.2.2 : ℕ) • w.2.2 := fun ω => by fun_prop
  have hdm : Measurable fun y => ‖g y - b y‖ₑ := (hg.sub hb).enorm
  have hvm : ∀ ω : Fin 2 × Fin 2 × Fin 2,
      Measurable fun z : G × G × G × G => ‖g (Cube.vtx ω z) - b (Cube.vtx ω z)‖ₑ := by
    intro ω
    have h : Measurable fun z : G × G × G × G => Cube.vtx ω z := by
      simp only [Cube.vtx]
      fun_prop
    exact hdm.comp h
  -- the pointwise telescoping bound
  have hpt : ∀ z : G × G × G × G,
      ‖Cube.cubeTerm (fun _ _ _ => g) z - Cube.cubeTerm (fun _ _ _ => b) z‖ₑ ≤
        ∑ ω : Fin 2 × Fin 2 × Fin 2, ‖g (Cube.vtx ω z) - b (Cube.vtx ω z)‖ₑ := by
    intro z
    obtain ⟨x, a, c, d⟩ := z
    rw [Cube.cubeTerm_eq_prod, Cube.cubeTerm_eq_prod]
    have h := norm_prod_sub_prod_le univ
      (fun ω => Cube.cj ω (g (Cube.vtx ω (x, a, c, d))))
      (fun ω => Cube.cj ω (b (Cube.vtx ω (x, a, c, d))))
      (fun ω _ => by rw [norm_cj]; exact hg1 _) (fun ω _ => by rw [norm_cj]; exact hb1 _)
    simp only [cj_sub, norm_cj] at h
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖∏ ω, Cube.cj ω (g (Cube.vtx ω (x, a, c, d))) -
          ∏ ω, Cube.cj ω (b (Cube.vtx ω (x, a, c, d)))‖
        ≤ ENNReal.ofReal (∑ ω, ‖g (Cube.vtx ω (x, a, c, d)) - b (Cube.vtx ω (x, a, c, d))‖) :=
          ENNReal.ofReal_le_ofReal h
      _ = ∑ ω : Fin 2 × Fin 2 × Fin 2,
            ‖g (Cube.vtx ω (x, a, c, d)) - b (Cube.vtx ω (x, a, c, d))‖ₑ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ => norm_nonneg _)]
          simp only [ofReal_norm]
  -- each vertex integrates to `‖g − b‖₁`
  have hvert : ∀ ω : Fin 2 × Fin 2 × Fin 2,
      ∫⁻ z, ‖g (Cube.vtx ω z) - b (Cube.vtx ω z)‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) =
        ∫⁻ y, ‖g y - b y‖ₑ ∂μ := by
    intro ω
    simp only [vtx_eq]
    exact lintegral_vertex μ (μ.prod (μ.prod μ)) (F := fun y => ‖g y - b y‖ₑ) hdm (hsm ω)
  unfold Cube.gowers8 Cube.cubeForm
  rw [← integral_sub (hT g hg hg1) (hT b hb hb1)]
  calc ‖∫ z, Cube.cubeTerm (fun _ _ _ => g) z - Cube.cubeTerm (fun _ _ _ => b) z
        ∂(μ.prod (μ.prod (μ.prod μ)))‖ₑ
      ≤ ∫⁻ z, ‖Cube.cubeTerm (fun _ _ _ => g) z - Cube.cubeTerm (fun _ _ _ => b) z‖ₑ
          ∂(μ.prod (μ.prod (μ.prod μ))) := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, ∑ ω : Fin 2 × Fin 2 × Fin 2, ‖g (Cube.vtx ω z) - b (Cube.vtx ω z)‖ₑ
          ∂(μ.prod (μ.prod (μ.prod μ))) := lintegral_mono hpt
    _ = ∑ ω : Fin 2 × Fin 2 × Fin 2,
          ∫⁻ z, ‖g (Cube.vtx ω z) - b (Cube.vtx ω z)‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) :=
        lintegral_finsetSum' _ fun ω _ => (hvm ω).aemeasurable
    _ = ∑ _ω : Fin 2 × Fin 2 × Fin 2, ∫⁻ y, ‖g y - b y‖ₑ ∂μ :=
        Finset.sum_congr rfl fun ω _ => hvert ω
    _ = 8 * ∫⁻ y, ‖g y - b y‖ₑ ∂μ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num

end

/-- The telescoping bound on `T₁₆` with its probability Haar measure. -/
theorem gowers8_L1_lipschitz_circle [Fact ((0 : ℝ) < 16)]
    [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
    [MeasurableSub₂ (AddCircle (16 : ℝ))] (g b : AddCircle (16 : ℝ) → ℂ) (hg : Measurable g)
    (hb : Measurable b) (hg1 : ∀ y, ‖g y‖ ≤ 1) (hb1 : ∀ y, ‖b y‖ ≤ 1) :
    ‖Cube.gowers8 AddCircle.haarAddCircle g - Cube.gowers8 AddCircle.haarAddCircle b‖ₑ ≤
      8 * ∫⁻ y, ‖g y - b y‖ₑ ∂AddCircle.haarAddCircle :=
  gowers8_L1_lipschitz _ g b hg hb hg1 hb1

end OpenAI086.Manuscript.Telescope

#print axioms OpenAI086.Manuscript.Telescope.gowers8_L1_lipschitz
