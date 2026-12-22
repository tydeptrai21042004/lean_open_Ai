import Mathlib

/-!
# The local form `H_I` (p. 4); Lemma 2.1 at the endpoint `(1, 1, ∞, ∞)`; Lemma 4.11, second bound

For an interval `I` of length `r` and a kernel `w_I`, the paper (p. 4) defines

  `H_I(z₀, z₁, z₂, z₃) = r⁻² ∫_{ℝ²} w_I(x, t) ∏_{j=0}^{3} z_j(x + j t) dx dt`.

This file proves:

* `lintegral_comp_mul_real` — `∫ g(c t) dt = |c|⁻¹ ∫ g` for `c ≠ 0`.
* `progression_two_L1` — the change of variables `(x, t) ↦ (y_j, y_i)`:
  `∫∫ f(x + j t) g(x + i t) dx dt = |i - j|⁻¹ ∫ f ∫ g` for `i ≠ j`
  (Lebesgue integrals, any measurable `f, g ≥ 0`).
* `enorm_prod_two_slots` — a product of four complex numbers, two of them free and two
  bounded by `B`.
* `HI_two_L1` — **Lemma 2.1 with `p_a = p_b = 1` and the other two exponents `∞`**, which is
  also **the second bound of Lemma 4.11**: for any two distinct slots `a ≠ b`,

  `|H_I(z)| ≤ W · B² · |b - a|⁻¹ · ‖z_a‖_{1,I} ‖z_b‖_{1,I}`,

  when `|w_I| ≤ W`, `w_I(x, t) ≠ 0` only if every `x + j t` lies in `I`, and the two other
  inputs are bounded by `B`. Norms with subscript `I` are normalized: `‖f‖_{1,I} = r⁻¹ ∫_I |f|`.

The kernel enters only through `W` and the support condition, which is admissibility
condition (1) on p. 4 (the margin `c₀ r` is not needed here) together with the supremum bound
from condition (3).
-/

namespace OpenAI086.Manuscript.LocalForm

open MeasureTheory Set Finset
open scoped ENNReal

noncomputable section

/-- The local form `H_I(z₀, z₁, z₂, z₃)` with kernel `w` at scale `r`. -/
def HI (r : ℝ) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) : ℂ :=
  (((r ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t)

/-- Dilation of Lebesgue measure. -/
theorem lintegral_comp_mul_real {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g (c * t) = ENNReal.ofReal |c⁻¹| * ∫⁻ s, g s := by
  rw [← lintegral_map hg (measurable_const_mul c), Real.map_volume_mul_left hc,
    lintegral_smul_measure, smul_eq_mul]

/-- **Two progression coordinates**: `∫∫ f(x + j t) g(x + i t) = |i - j|⁻¹ ∫ f ∫ g`. -/
theorem progression_two_L1 {i j : ℝ} (hij : i ≠ j) {f g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ x, ∫⁻ t, f (x + j * t) * g (x + i * t) =
      ENNReal.ofReal |(i - j)⁻¹| * (∫⁻ y, f y) * ∫⁻ y, g y := by
  have hc : i - j ≠ 0 := sub_ne_zero.2 hij
  have hm1 : AEMeasurable (Function.uncurry fun x t => f (x + j * t) * g (x + i * t))
      (volume.prod volume) := by
    have : Measurable fun p : ℝ × ℝ => f (p.1 + j * p.2) * g (p.1 + i * p.2) := by fun_prop
    exact this.aemeasurable
  have hm2 : AEMeasurable (Function.uncurry fun y t => f y * g (y + (i - j) * t))
      (volume.prod volume) := by
    have : Measurable fun p : ℝ × ℝ => f p.1 * g (p.1 + (i - j) * p.2) := by fun_prop
    exact this.aemeasurable
  calc ∫⁻ x, ∫⁻ t, f (x + j * t) * g (x + i * t)
      = ∫⁻ t, ∫⁻ x, f (x + j * t) * g (x + i * t) := lintegral_lintegral_swap hm1
    _ = ∫⁻ t, ∫⁻ y, f y * g (y + (i - j) * t) := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_add_right_eq_self (fun y => f y * g (y + (i - j) * t)) (j * t)]
        refine lintegral_congr fun x => ?_
        show f (x + j * t) * g (x + i * t) = f (x + j * t) * g (x + j * t + (i - j) * t)
        rw [show x + j * t + (i - j) * t = x + i * t by ring]
    _ = ∫⁻ y, ∫⁻ t, f y * g (y + (i - j) * t) := lintegral_lintegral_swap hm2
    _ = ∫⁻ y, f y * (ENNReal.ofReal |(i - j)⁻¹| * ∫⁻ s, g s) := by
        refine lintegral_congr fun y => ?_
        have hgy : Measurable fun s => g (y + s) := hg.comp (measurable_const_add y)
        have hgt : Measurable fun t => g (y + (i - j) * t) :=
          hgy.comp (measurable_const_mul (i - j))
        rw [lintegral_const_mul _ hgt, lintegral_comp_mul_real hc (g := fun s => g (y + s)) hgy,
          lintegral_add_left_eq_self g y]
    _ = ENNReal.ofReal |(i - j)⁻¹| * (∫⁻ y, f y) * ∫⁻ y, g y := by
        rw [lintegral_mul_const _ hf]
        ring

/-- `|∏ u_j| ≤ |u_a| |u_b| B²` when the two other factors are bounded by `B`. -/
theorem enorm_prod_two_slots {a b : Fin 4} (hab : a ≠ b) (u : Fin 4 → ℂ) (B : ℝ≥0∞)
    (hB : ∀ j, j ≠ a → j ≠ b → ‖u j‖ₑ ≤ B) :
    ‖∏ j, u j‖ₑ ≤ ‖u a‖ₑ * ‖u b‖ₑ * B ^ 2 := by
  have e1 : ‖∏ j, u j‖ₑ = ∏ j, ‖u j‖ₑ := by
    rw [← ofReal_norm, Complex.norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun j _ => norm_nonneg _)]
    simp only [ofReal_norm]
  have hc : (univ \ ({a, b} : Finset (Fin 4))).card = 2 := by
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ ({a, b} : Finset (Fin 4)))
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair_eq_two_iff.2 hab] at h1
    omega
  have e2 : ∏ j, ‖u j‖ₑ ≤
      ∏ j, (({a, b} : Finset (Fin 4)).piecewise (fun j => ‖u j‖ₑ) (fun _ => B)) j := by
    refine Finset.prod_le_prod fun j _ => ?_
    by_cases h : j ∈ ({a, b} : Finset (Fin 4))
    · rw [Finset.piecewise_eq_of_mem _ _ _ h]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ h]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact hB j h.1 h.2
  have e3 : ∏ j, (({a, b} : Finset (Fin 4)).piecewise (fun j => ‖u j‖ₑ) (fun _ => B)) j =
      ‖u a‖ₑ * ‖u b‖ₑ * B ^ 2 := by
    rw [Finset.prod_piecewise, Finset.univ_inter, Finset.prod_pair hab, Finset.prod_const, hc]
  rw [e1]
  exact e2.trans (le_of_eq e3)

/-- **Lemma 2.1 at the endpoint `(1, 1, ∞, ∞)` and Lemma 4.11, second bound**: for two distinct
slots `a ≠ b`,
`|H_I(z)| ≤ W B² |b - a|⁻¹ ‖z_a‖_{1,I} ‖z_b‖_{1,I}`. -/
theorem HI_two_L1 (r : ℝ) (hr : 0 < r) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) (I : Set ℝ)
    (hI : MeasurableSet I) {a b : Fin 4} (hab : a ≠ b) (W B : ℝ≥0∞)
    (hw : ∀ x t, ‖w x t‖ₑ ≤ W)
    (hsupp : ∀ x t, w x t ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ I)
    (hB : ∀ j, j ≠ a → j ≠ b → ∀ y, ‖z j y‖ₑ ≤ B)
    (hza : Measurable (z a)) (hzb : Measurable (z b)) :
    ‖HI r w z‖ₑ ≤ W * B ^ 2 * ENNReal.ofReal |(((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))⁻¹| *
      (ENNReal.ofReal r⁻¹ * ∫⁻ y in I, ‖z a y‖ₑ) * (ENNReal.ofReal r⁻¹ * ∫⁻ y in I, ‖z b y‖ₑ) := by
  set Fa : ℝ → ℝ≥0∞ := I.indicator fun y => ‖z a y‖ₑ with hFa
  set Fb : ℝ → ℝ≥0∞ := I.indicator fun y => ‖z b y‖ₑ with hFb
  have mFa : Measurable Fa := hza.enorm.indicator hI
  have mFb : Measurable Fb := hzb.enorm.indicator hI
  have hba : ((b : ℕ) : ℝ) ≠ ((a : ℕ) : ℝ) := fun h => hab (Fin.ext (by exact_mod_cast h.symm))
  -- the pointwise bound
  have hpt : ∀ x t, ‖w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t)‖ₑ ≤
      (W * B ^ 2 * Fa (x + ((a : ℕ) : ℝ) * t)) * Fb (x + ((b : ℕ) : ℝ) * t) := by
    intro x t
    by_cases h : w x t = 0
    · simp [h]
    have ha := hsupp x t h a
    have hb := hsupp x t h b
    rw [hFa, hFb, Set.indicator_of_mem ha, Set.indicator_of_mem hb, enorm_mul]
    have hp := enorm_prod_two_slots hab (fun j => z j (x + ((j : ℕ) : ℝ) * t)) B
      (fun j h1 h2 => hB j h1 h2 _)
    calc ‖w x t‖ₑ * ‖∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t)‖ₑ
        ≤ W * (‖z a (x + ((a : ℕ) : ℝ) * t)‖ₑ * ‖z b (x + ((b : ℕ) : ℝ) * t)‖ₑ * B ^ 2) :=
          mul_le_mul' (hw x t) hp
      _ = W * B ^ 2 * ‖z a (x + ((a : ℕ) : ℝ) * t)‖ₑ * ‖z b (x + ((b : ℕ) : ℝ) * t)‖ₑ := by
          ring
  have hcore := progression_two_L1 hba (f := fun y => W * B ^ 2 * Fa y) (g := Fb)
    (mFa.const_mul _) mFb
  have hr2 : ENNReal.ofReal ((r ^ 2)⁻¹) = ENNReal.ofReal r⁻¹ * ENNReal.ofReal r⁻¹ := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), sq, mul_inv]
  have hnorm : ‖(((r ^ 2)⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal ((r ^ 2)⁻¹) := by
    rw [← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (r ^ 2)⁻¹)]
  unfold HI
  rw [enorm_mul, hnorm]
  calc ENNReal.ofReal ((r ^ 2)⁻¹) *
        ‖∫ x, ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t)‖ₑ
      ≤ ENNReal.ofReal ((r ^ 2)⁻¹) *
          ∫⁻ x, ∫⁻ t, ‖w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t)‖ₑ := by
        exact mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans
          (lintegral_mono fun x => enorm_integral_le_lintegral_enorm _))
    _ ≤ ENNReal.ofReal ((r ^ 2)⁻¹) *
          ∫⁻ x, ∫⁻ t, (W * B ^ 2 * Fa (x + ((a : ℕ) : ℝ) * t)) *
            Fb (x + ((b : ℕ) : ℝ) * t) := by
        exact mul_le_mul' le_rfl (lintegral_mono fun x => lintegral_mono fun t => hpt x t)
    _ = ENNReal.ofReal ((r ^ 2)⁻¹) * (ENNReal.ofReal |(((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))⁻¹| *
          (∫⁻ y, W * B ^ 2 * Fa y) * ∫⁻ y, Fb y) := by
        rw [hcore]
    _ = W * B ^ 2 * ENNReal.ofReal |(((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))⁻¹| *
          (ENNReal.ofReal r⁻¹ * ∫⁻ y in I, ‖z a y‖ₑ) *
            (ENNReal.ofReal r⁻¹ * ∫⁻ y in I, ‖z b y‖ₑ) := by
        rw [lintegral_const_mul _ mFa, hFa, hFb, lintegral_indicator hI, lintegral_indicator hI,
          hr2]
        ring

end

end OpenAI086.Manuscript.LocalForm

#print axioms OpenAI086.Manuscript.LocalForm.HI_two_L1
