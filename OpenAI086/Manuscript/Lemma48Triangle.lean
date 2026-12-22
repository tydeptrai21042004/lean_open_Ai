import OpenAI086.Manuscript.Lemma48Seminorm

/-!
# Lemma 4.8 of the manuscript (p. 23): `‖·‖_U` is a seminorm

With `‖f‖_U = |Λ(f, …, f)|^{1/8}` (`unorm`), for bounded measurable functions on `G`
(finite, translation-invariant `μ`; the paper's `T₁₆`):

* `cubeTerm_eq_prod` — the integrand as a product over the eight vertices `ω ∈ {0,1}³`,
  with conjugation `cj ω` on the vertices of odd weight.
* `cubeTerm_sum`, `gowers8_add_expand` — expanding the cube of `f₀ + f₁` into the `2⁸` mixed
  cube forms.
* `unorm_add` — **the triangle inequality**, by the paper's argument: apply cube Cauchy–Schwarz
  (`gowers_cauchy_schwarz`) to each mixed term and sum, `∑_t ∏_ω ‖f_{t(ω)}‖_U = (‖f₀‖_U + ‖f₁‖_U)⁸`.
* `unorm_const_mul` — homogeneity `‖c f‖_U = |c| ‖f‖_U`.
* `gowers8_nonneg` (previous file) — nonnegativity.
-/

namespace OpenAI086.Manuscript.Cube

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G]

/-- The cube seminorm `‖f‖_U = |‖f‖_U⁸|^{1/8}`. -/
def unorm (μ : Measure G) (f : G → ℂ) : ℝ≥0∞ := ‖gowers8 μ f‖ₑ ^ ((1 : ℝ) / 8)

/-- The vertex `x + ω · h`. -/
def vtx (ω : Fin 2 × Fin 2 × Fin 2) (z : G × G × G × G) : G :=
  z.1 + (ω.1 : ℕ) • z.2.1 + (ω.2.1 : ℕ) • z.2.2.1 + (ω.2.2 : ℕ) • z.2.2.2

/-- Conjugation `C^{|ω|}`. -/
def cj (ω : Fin 2 × Fin 2 × Fin 2) (u : ℂ) : ℂ :=
  (⇑(starRingEnd ℂ))^[((ω.1 : ℕ) + (ω.2.1 : ℕ) + (ω.2.2 : ℕ)) % 2] u

theorem iterate_conj_add (n : ℕ) (u v : ℂ) :
    (⇑(starRingEnd ℂ))^[n] (u + v) = (⇑(starRingEnd ℂ))^[n] u + (⇑(starRingEnd ℂ))^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_add]

theorem cj_add (ω : Fin 2 × Fin 2 × Fin 2) (u v : ℂ) : cj ω (u + v) = cj ω u + cj ω v :=
  iterate_conj_add _ u v

/-- **The integrand as a product over the eight vertices.** -/
theorem cubeTerm_eq_prod (h : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) :
    cubeTerm h (x, a, b, c) =
      ∏ ω : Fin 2 × Fin 2 × Fin 2, cj ω (h ω.1 ω.2.1 ω.2.2 (vtx ω (x, a, b, c))) := by
  simp only [Fintype.prod_prod_type, Fin.prod_univ_two, cj, vtx, Fin.val_zero, Fin.val_one,
    zero_nsmul, one_nsmul, add_zero, Nat.reduceAdd, Nat.reduceMod, Function.iterate_zero,
    Function.iterate_one, id_eq, cubeTerm, FA, FB]
  ring

/-- Choose `f_{t(ω)}` at the vertex `ω`. -/
def sel (F : Fin 2 → G → ℂ) (t : Fin 2 × Fin 2 × Fin 2 → Fin 2) :
    Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j k => F (t (i, j, k))

/-- **Expanding the cube of `f₀ + f₁`** (pointwise). -/
theorem cubeTerm_sum (F : Fin 2 → G → ℂ) (x a b c : G) :
    cubeTerm (fun _ _ _ => F 0 + F 1) (x, a, b, c) =
      ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2, cubeTerm (sel F t) (x, a, b, c) :=
  calc cubeTerm (fun _ _ _ => F 0 + F 1) (x, a, b, c)
      = ∏ ω : Fin 2 × Fin 2 × Fin 2, cj ω ((F 0 + F 1) (vtx ω (x, a, b, c))) :=
        cubeTerm_eq_prod _ x a b c
    _ = ∏ ω : Fin 2 × Fin 2 × Fin 2, ∑ j : Fin 2, cj ω (F j (vtx ω (x, a, b, c))) :=
        Finset.prod_congr rfl fun ω _ => by rw [Pi.add_apply, cj_add, Fin.sum_univ_two]
    _ = ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2,
          ∏ ω : Fin 2 × Fin 2 × Fin 2, cj ω (F (t ω) (vtx ω (x, a, b, c))) :=
        Fintype.prod_sum _
    _ = ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2, cubeTerm (sel F t) (x, a, b, c) :=
        Finset.sum_congr rfl fun t _ => (cubeTerm_eq_prod (sel F t) x a b c).symm

theorem cubeTerm_bound (h : Fin 2 → Fin 2 → Fin 2 → G → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i j k x, ‖h i j k x‖ ≤ C) (z : G × G × G × G) :
    ‖cubeTerm h z‖ ≤ C ^ 4 * C ^ 4 := by
  show ‖FA h z.1 z.2.1 z.2.2.1 z.2.2.2 * FB h z.1 z.2.1 z.2.2.1 z.2.2.2‖ ≤ C ^ 4 * C ^ 4
  rw [norm_mul]
  exact mul_le_mul
    (norm4_le hC (hb _ _ _ _) (norm_conj_le (hb _ _ _ _)) (norm_conj_le (hb _ _ _ _))
      (norm_conj_le (hb _ _ _ _)))
    (norm4_le hC (hb _ _ _ _) (hb _ _ _ _) (hb _ _ _ _) (norm_conj_le (hb _ _ _ _)))
    (norm_nonneg _) (pow_nonneg hC 4)

/-- **Homogeneity of the integrand**: `Λ(c f) = |c|⁸ Λ(f)` pointwise. -/
theorem cubeTerm_const_mul (c : ℂ) (f : G → ℂ) (x a b d : G) :
    cubeTerm (fun _ _ _ y => c * f y) (x, a, b, d) =
      ((‖c‖ ^ 8 : ℝ) : ℂ) * cubeTerm (fun _ _ _ => f) (x, a, b, d) := by
  have hc : ((‖c‖ ^ 8 : ℝ) : ℂ) = (c * conj c) ^ 4 := by
    rw [Complex.mul_conj']
    push_cast
    ring
  simp only [cubeTerm, FA, FB, map_mul]
  rw [hc]
  ring

variable (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]

theorem gowers8_const_mul (c : ℂ) (f : G → ℂ) :
    gowers8 μ (fun y => c * f y) = ((‖c‖ ^ 8 : ℝ) : ℂ) * gowers8 μ f := by
  unfold gowers8 cubeForm
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  obtain ⟨x, a, b, d⟩ := z
  exact cubeTerm_const_mul c f x a b d

/-- **Homogeneity**: `‖c f‖_U = |c| ‖f‖_U`. -/
theorem unorm_const_mul (c : ℂ) (f : G → ℂ) :
    unorm μ (fun y => c * f y) = ‖c‖ₑ * unorm μ f := by
  unfold unorm
  have e : ‖((‖c‖ ^ 8 : ℝ) : ℂ)‖ₑ = ‖c‖ₑ ^ 8 := by
    rw [← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖c‖ ^ 8),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [gowers8_const_mul, enorm_mul, e,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  congr 1
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Expanding the cube of `f₀ + f₁`** into the `2⁸` mixed cube forms. -/
theorem gowers8_add_expand (F : Fin 2 → G → ℂ) (hm : ∀ j, Measurable (F j)) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ j x, ‖F j x‖ ≤ C) :
    gowers8 μ (F 0 + F 1) = ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2, cubeForm μ (sel F t) := by
  have hint : ∀ t ∈ (univ : Finset (Fin 2 × Fin 2 × Fin 2 → Fin 2)),
      Integrable (cubeTerm (sel F t)) (μ.prod (μ.prod (μ.prod μ))) := fun t _ =>
    Integrable.of_bound
      (cubeTerm_measurable (sel F t) fun i j k => hm _).aestronglyMeasurable (C ^ 4 * C ^ 4)
      (ae_of_all _ fun z => cubeTerm_bound (sel F t) hC (fun i j k => hb _) z)
  unfold gowers8 cubeForm
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  obtain ⟨x, a, b, c⟩ := z
  exact cubeTerm_sum F x a b c

/-- **Lemma 4.8, the triangle inequality**: `‖f₀ + f₁‖_U ≤ ‖f₀‖_U + ‖f₁‖_U`. -/
theorem unorm_add (F : Fin 2 → G → ℂ) (hm : ∀ j, Measurable (F j)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j x, ‖F j x‖ ≤ C) :
    unorm μ (F 0 + F 1) ≤ unorm μ (F 0) + unorm μ (F 1) := by
  have key : ‖gowers8 μ (F 0 + F 1)‖ₑ ≤ (unorm μ (F 0) + unorm μ (F 1)) ^ 8 := by
    rw [gowers8_add_expand μ F hm hC hb]
    calc ‖∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2, cubeForm μ (sel F t)‖ₑ
        ≤ ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2, ‖cubeForm μ (sel F t)‖ₑ := enorm_sum_le _ _
      _ ≤ ∑ t : Fin 2 × Fin 2 × Fin 2 → Fin 2,
            ∏ ω : Fin 2 × Fin 2 × Fin 2, unorm μ (F (t ω)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          refine (gowers_cauchy_schwarz μ (sel F t) (fun i j k => hm _) hC
            (fun i j k => hb _)).trans (le_of_eq ?_)
          simp only [Fintype.prod_prod_type]
          rfl
      _ = ∏ ω : Fin 2 × Fin 2 × Fin 2, ∑ j : Fin 2, unorm μ (F j) :=
          (Fintype.prod_sum fun (_ : Fin 2 × Fin 2 × Fin 2) (j : Fin 2) => unorm μ (F j)).symm
      _ = (unorm μ (F 0) + unorm μ (F 1)) ^ 8 := by
          rw [Finset.prod_const, Fin.sum_univ_two]
          norm_num [Finset.card_univ, Fintype.card_prod]
  calc unorm μ (F 0 + F 1)
      ≤ ((unorm μ (F 0) + unorm μ (F 1)) ^ 8) ^ ((1 : ℝ) / 8) :=
        ENNReal.rpow_le_rpow key (by norm_num)
    _ = unorm μ (F 0) + unorm μ (F 1) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- The triangle inequality for two named functions. -/
theorem unorm_add' (f g : G → ℂ) (hf : Measurable f) (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hfb : ∀ x, ‖f x‖ ≤ C) (hgb : ∀ x, ‖g x‖ ≤ C) :
    unorm μ (f + g) ≤ unorm μ f + unorm μ g :=
  unorm_add μ ![f, g] (fun j => by fin_cases j <;> assumption) hC
    (fun j => by fin_cases j <;> assumption)

end

end OpenAI086.Manuscript.Cube

#print axioms OpenAI086.Manuscript.Cube.unorm_add
#print axioms OpenAI086.Manuscript.Cube.unorm_const_mul
