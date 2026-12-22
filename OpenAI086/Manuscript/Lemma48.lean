import Mathlib

/-!
# Lemma 4.8 of the manuscript (p. 22): the mixed cube form and its `L²` bound

On an abelian group `G` with a translation- and negation-invariant measure `μ` (for the paper,
the circle `T₁₆ = ℝ/16ℤ` with its probability Haar measure), the mixed cube form with eight
functions `g_ω`, `ω ∈ {0,1}³`, is

  `Λ(g) = ∫ ∏_ω C^{|ω|} g_ω(x + ω·h) dμ(x) dμ(h₁) dμ(h₂) dμ(h₃)`,

written out in `cubeTerm`, with complex conjugation on the vertices of odd weight.

* `cube_L2` — **Lemma 4.8, the mixed estimate**: `|Λ(g)| ≤ ∏_ω ‖g_ω‖_{L²}`, by the paper's
  argument: split the vertices into `{000,100,010,001}` and `{110,101,011,111}`,
  Cauchy–Schwarz, then change variables so each squared integral factors.
* `gowers_le_L2`: consequently `‖g‖_U⁸ = Λ(g,…,g) ≤ ‖g‖₂⁸`.
* `cube_L2_circle`: the statement on `T₁₆` with `haarAddCircle`.

* `cubeTerm_integrable`, `cube_lipschitz`: **continuity in `L²`**: changing one vertex
  function changes the form by at most the `L²` distance times the other seven norms.

Still to do for Lemma 4.8: the seminorm property (iterated cube Cauchy–Schwarz).
-/

namespace OpenAI086.Manuscript.Cube

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G]

/-- The first four vertices `000, 100, 010, 001`. -/
def FA (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) : ℂ :=
  g 0 0 0 x * conj (g 1 0 0 (x + a)) * conj (g 0 1 0 (x + b)) * conj (g 0 0 1 (x + c))

/-- The last four vertices `110, 101, 011, 111`. -/
def FB (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) : ℂ :=
  g 1 1 0 (x + a + b) * g 1 0 1 (x + a + c) * g 0 1 1 (x + b + c) *
    conj (g 1 1 1 (x + a + b + c))

/-- The integrand `∏_ω C^{|ω|} g_ω(x + ω·h)`. -/
def cubeTerm (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (z : G × G × G × G) : ℂ :=
  FA g z.1 z.2.1 z.2.2.1 z.2.2.2 * FB g z.1 z.2.1 z.2.2.1 z.2.2.2

/-- The mixed cube form. -/
def cubeForm (μ : Measure G) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : ℂ :=
  ∫ z, cubeTerm g z ∂(μ.prod (μ.prod (μ.prod μ)))

/-- `‖g‖_U⁸`: the cube form with all eight functions equal. -/
def gowers8 (μ : Measure G) (f : G → ℂ) : ℂ := cubeForm μ fun _ _ _ => f

theorem enorm_conj' (w : ℂ) : ‖conj w‖ₑ = ‖w‖ₑ := RCLike.enorm_conj (K := ℂ) w

/-- Squared moduli. -/
def sq2 (f : G → ℂ) (y : G) : ℝ≥0∞ := ‖f y‖ₑ ^ (2 : ℝ)

theorem sq2_measurable {f : G → ℂ} (hf : Measurable f) : Measurable (sq2 f) :=
  hf.enorm.pow_const _

theorem eLp2 (μ : Measure G) {f : G → ℂ} (hf : Measurable f) :
    eLpNorm f 2 μ = (∫⁻ y, sq2 f y ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  unfold sq2
  norm_num

theorem rpow_mul_two (x y : ℝ≥0∞) : (x * y) ^ (2 : ℝ) = x ^ (2 : ℝ) * y ^ (2 : ℝ) :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

theorem FA_enorm (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) :
    ‖FA g x a b c‖ₑ = ‖g 0 0 0 x‖ₑ * ‖g 1 0 0 (x + a)‖ₑ * ‖g 0 1 0 (x + b)‖ₑ *
      ‖g 0 0 1 (x + c)‖ₑ := by
  unfold FA
  rw [enorm_mul, enorm_mul, enorm_mul, enorm_conj', enorm_conj', enorm_conj']

theorem FB_enorm (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) :
    ‖FB g x a b c‖ₑ = ‖g 1 1 0 (x + a + b)‖ₑ * ‖g 1 0 1 (x + a + c)‖ₑ *
      ‖g 0 1 1 (x + b + c)‖ₑ * ‖g 1 1 1 (x + a + b + c)‖ₑ := by
  unfold FB
  rw [enorm_mul, enorm_mul, enorm_mul, enorm_conj']

theorem FA_sq (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) :
    ‖FA g x a b c‖ₑ ^ (2 : ℝ) = sq2 (g 0 0 0) x * sq2 (g 1 0 0) (x + a) *
      sq2 (g 0 1 0) (x + b) * sq2 (g 0 0 1) (x + c) := by
  rw [FA_enorm]
  unfold sq2
  rw [rpow_mul_two, rpow_mul_two, rpow_mul_two]

theorem FB_sq (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x a b c : G) :
    ‖FB g x a b c‖ₑ ^ (2 : ℝ) = sq2 (g 1 1 0) (x + a + b) * sq2 (g 1 0 1) (x + a + c) *
      sq2 (g 0 1 1) (x + b + c) * sq2 (g 1 1 1) (x + a + b + c) := by
  rw [FB_enorm]
  unfold sq2
  rw [rpow_mul_two, rpow_mul_two, rpow_mul_two]

variable (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- `∫ f(x + y) dμ(y) = ∫ f`. -/
theorem lint_add (f : G → ℝ≥0∞) (x : G) : ∫⁻ y, f (x + y) ∂μ = ∫⁻ y, f y ∂μ :=
  lintegral_add_left_eq_self f x

/-- `∫ f(x - y) dμ(y) = ∫ f`. -/
theorem lint_sub (f : G → ℝ≥0∞) (x : G) : ∫⁻ y, f (x - y) ∂μ = ∫⁻ y, f y ∂μ :=
  lintegral_sub_left_eq_self f x

/-- Three translated factors in independent variables. -/
theorem lint_three {f1 f2 f3 : G → ℝ≥0∞} (h1 : Measurable f1) (h2 : Measurable f2)
    (h3 : Measurable f3) (u1 u2 u3 : G → G) (hu1 : Measurable u1) (hu2 : Measurable u2)
    (hu3 : Measurable u3) (e1 : ∫⁻ y, f1 (u1 y) ∂μ = ∫⁻ y, f1 y ∂μ)
    (e2 : ∫⁻ y, f2 (u2 y) ∂μ = ∫⁻ y, f2 y ∂μ) (e3 : ∫⁻ y, f3 (u3 y) ∂μ = ∫⁻ y, f3 y ∂μ) :
    ∫⁻ w, f1 (u1 w.1) * (f2 (u2 w.2.1) * f3 (u3 w.2.2)) ∂(μ.prod (μ.prod μ)) =
      (∫⁻ y, f1 y ∂μ) * ((∫⁻ y, f2 y ∂μ) * ∫⁻ y, f3 y ∂μ) := by
  have k1 : ∫⁻ v, f2 (u2 v.1) * f3 (u3 v.2) ∂(μ.prod μ) =
      (∫⁻ y, f2 (u2 y) ∂μ) * ∫⁻ y, f3 (u3 y) ∂μ :=
    lintegral_prod_mul (f := fun y => f2 (u2 y)) (g := fun y => f3 (u3 y))
      (h2.comp hu2).aemeasurable (h3.comp hu3).aemeasurable
  have k2 : ∫⁻ w, f1 (u1 w.1) * (f2 (u2 w.2.1) * f3 (u3 w.2.2)) ∂(μ.prod (μ.prod μ)) =
      (∫⁻ y, f1 (u1 y) ∂μ) * ∫⁻ v, f2 (u2 v.1) * f3 (u3 v.2) ∂(μ.prod μ) :=
    lintegral_prod_mul (f := fun y => f1 (u1 y)) (g := fun v : G × G => f2 (u2 v.1) * f3 (u3 v.2))
      (h1.comp hu1).aemeasurable
      (((h2.comp hu2).comp measurable_fst).mul ((h3.comp hu3).comp measurable_snd)).aemeasurable
  rw [k2, k1, e1, e2, e3]

/-- **The first squared integral factors.** -/
theorem lintegral_FA (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hg : ∀ i j k, Measurable (g i j k)) :
    ∫⁻ z, ‖FA g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ ^ (2 : ℝ) ∂(μ.prod (μ.prod (μ.prod μ))) =
      (∫⁻ y, sq2 (g 0 0 0) y ∂μ) * ((∫⁻ y, sq2 (g 1 0 0) y ∂μ) *
        ((∫⁻ y, sq2 (g 0 1 0) y ∂μ) * ∫⁻ y, sq2 (g 0 0 1) y ∂μ)) := by
  have m := fun i j k => sq2_measurable (hg i j k)
  have m000 := m 0 0 0
  have m100 := m 1 0 0
  have m010 := m 0 1 0
  have m001 := m 0 0 1
  simp_rw [FA_sq]
  have inner : ∀ x : G, ∫⁻ w, sq2 (g 0 0 0) x * sq2 (g 1 0 0) (x + w.1) *
      sq2 (g 0 1 0) (x + w.2.1) * sq2 (g 0 0 1) (x + w.2.2) ∂(μ.prod (μ.prod μ)) =
      sq2 (g 0 0 0) x * ((∫⁻ y, sq2 (g 1 0 0) y ∂μ) *
        ((∫⁻ y, sq2 (g 0 1 0) y ∂μ) * ∫⁻ y, sq2 (g 0 0 1) y ∂μ)) := by
    intro x
    have e : ∀ w : G × G × G, sq2 (g 0 0 0) x * sq2 (g 1 0 0) (x + w.1) *
        sq2 (g 0 1 0) (x + w.2.1) * sq2 (g 0 0 1) (x + w.2.2) =
        sq2 (g 0 0 0) x * (sq2 (g 1 0 0) (x + w.1) *
          (sq2 (g 0 1 0) (x + w.2.1) * sq2 (g 0 0 1) (x + w.2.2))) := fun w => by ring
    rw [lintegral_congr e, lintegral_const_mul _ (by fun_prop)]
    rw [lint_three μ m100 m010 m001 (fun y => x + y) (fun y => x + y)
      (fun y => x + y) (by fun_prop) (by fun_prop) (by fun_prop) (lint_add μ (sq2 (g 1 0 0)) x)
      (lint_add μ (sq2 (g 0 1 0)) x) (lint_add μ (sq2 (g 0 0 1)) x)]
  calc _ = ∫⁻ x, sq2 (g 0 0 0) x * ((∫⁻ y, sq2 (g 1 0 0) y ∂μ) *
          ((∫⁻ y, sq2 (g 0 1 0) y ∂μ) * ∫⁻ y, sq2 (g 0 0 1) y ∂μ)) ∂μ := by
        rw [lintegral_prod _ (by fun_prop)]
        exact lintegral_congr inner
    _ = _ := lintegral_mul_const _ m000

/-- **The second squared integral factors**, after `x ↦ x - (h₁+h₂+h₃)` and `hᵢ ↦ -hᵢ`. -/
theorem lintegral_FB (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hg : ∀ i j k, Measurable (g i j k)) :
    ∫⁻ z, ‖FB g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ ^ (2 : ℝ) ∂(μ.prod (μ.prod (μ.prod μ))) =
      (∫⁻ y, sq2 (g 1 1 1) y ∂μ) * ((∫⁻ y, sq2 (g 0 1 1) y ∂μ) *
        ((∫⁻ y, sq2 (g 1 0 1) y ∂μ) * ∫⁻ y, sq2 (g 1 1 0) y ∂μ)) := by
  have m := fun i j k => sq2_measurable (hg i j k)
  have m110 := m 1 1 0
  have m101 := m 1 0 1
  have m011 := m 0 1 1
  have m111 := m 1 1 1
  simp_rw [FB_sq]
  set φ : G × G × G → G → ℝ≥0∞ := fun w y => sq2 (g 1 1 1) y *
    (sq2 (g 0 1 1) (y - w.1) * (sq2 (g 1 0 1) (y - w.2.1) * sq2 (g 1 1 0) (y - w.2.2)))
    with hφ
  -- the shift `x ↦ x + (h₁ + h₂ + h₃)`
  have shift : ∀ w : G × G × G, ∫⁻ x, sq2 (g 1 1 0) (x + w.1 + w.2.1) *
      sq2 (g 1 0 1) (x + w.1 + w.2.2) * sq2 (g 0 1 1) (x + w.2.1 + w.2.2) *
      sq2 (g 1 1 1) (x + w.1 + w.2.1 + w.2.2) ∂μ = ∫⁻ y, φ w y ∂μ := by
    intro w
    have e : ∀ x : G, sq2 (g 1 1 0) (x + w.1 + w.2.1) * sq2 (g 1 0 1) (x + w.1 + w.2.2) *
        sq2 (g 0 1 1) (x + w.2.1 + w.2.2) * sq2 (g 1 1 1) (x + w.1 + w.2.1 + w.2.2) =
        φ w (w.1 + w.2.1 + w.2.2 + x) := by
      intro x
      simp only [hφ]
      have e1 : w.1 + w.2.1 + w.2.2 + x - w.1 = x + w.2.1 + w.2.2 := by abel
      have e2 : w.1 + w.2.1 + w.2.2 + x - w.2.1 = x + w.1 + w.2.2 := by abel
      have e3 : w.1 + w.2.1 + w.2.2 + x - w.2.2 = x + w.1 + w.2.1 := by abel
      have e4 : w.1 + w.2.1 + w.2.2 + x = x + w.1 + w.2.1 + w.2.2 := by abel
      rw [e1, e2, e3, e4]
      ring
    rw [lintegral_congr e]
    exact lint_add μ (φ w) (w.1 + w.2.1 + w.2.2)
  have hmφ : AEMeasurable (Function.uncurry φ) ((μ.prod (μ.prod μ)).prod μ) :=
    (show Measurable fun p : (G × G × G) × G => sq2 (g 1 1 1) p.2 *
        (sq2 (g 0 1 1) (p.2 - p.1.1) * (sq2 (g 1 0 1) (p.2 - p.1.2.1) *
          sq2 (g 1 1 0) (p.2 - p.1.2.2))) by fun_prop).aemeasurable
  have inner : ∀ y : G, ∫⁻ w, φ w y ∂(μ.prod (μ.prod μ)) =
      sq2 (g 1 1 1) y * ((∫⁻ y, sq2 (g 0 1 1) y ∂μ) *
        ((∫⁻ y, sq2 (g 1 0 1) y ∂μ) * ∫⁻ y, sq2 (g 1 1 0) y ∂μ)) := by
    intro y
    simp only [hφ]
    rw [lintegral_const_mul _ (by fun_prop)]
    rw [lint_three μ m011 m101 m110 (fun h => y - h) (fun h => y - h)
      (fun h => y - h) (by fun_prop) (by fun_prop) (by fun_prop) (lint_sub μ (sq2 (g 0 1 1)) y)
      (lint_sub μ (sq2 (g 1 0 1)) y) (lint_sub μ (sq2 (g 1 1 0)) y)]
  calc _ = ∫⁻ w, ∫⁻ y, φ w y ∂μ ∂(μ.prod (μ.prod μ)) := by
        rw [lintegral_prod_symm _ (by fun_prop)]
        exact lintegral_congr shift
    _ = ∫⁻ y, ∫⁻ w, φ w y ∂(μ.prod (μ.prod μ)) ∂μ := lintegral_lintegral_swap hmφ
    _ = ∫⁻ y, sq2 (g 1 1 1) y * ((∫⁻ y, sq2 (g 0 1 1) y ∂μ) *
          ((∫⁻ y, sq2 (g 1 0 1) y ∂μ) * ∫⁻ y, sq2 (g 1 1 0) y ∂μ)) ∂μ := lintegral_congr inner
    _ = _ := lintegral_mul_const _ m111

/-- The absolute cube integral is bounded by the product of the `L²` norms. -/
theorem lintegral_cube_le (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ)
    (hg : ∀ i j k, Measurable (g i j k)) :
    ∫⁻ z, ‖cubeTerm g z‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) ≤
      ∏ i, ∏ j, ∏ k, eLpNorm (g i j k) 2 μ := by
  have h000 := hg 0 0 0
  have h100 := hg 1 0 0
  have h010 := hg 0 1 0
  have h001 := hg 0 0 1
  have h110 := hg 1 1 0
  have h101 := hg 1 0 1
  have h011 := hg 0 1 1
  have h111 := hg 1 1 1
  have mA : Measurable fun z : G × G × G × G => ‖FA g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ := by
    simp_rw [FA_enorm]
    fun_prop
  have mB : Measurable fun z : G × G × G × G => ‖FB g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ := by
    simp_rw [FB_enorm]
    fun_prop
  have h1 : ∫⁻ z, ‖cubeTerm g z‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) ≤
      ∫⁻ z, ‖FA g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ *
      ‖FB g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) := by
    refine le_of_eq (lintegral_congr fun z => ?_)
    unfold cubeTerm
    rw [enorm_mul]
  have h2 : ∫⁻ z, ‖FA g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ * ‖FB g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ
        ∂(μ.prod (μ.prod (μ.prod μ))) ≤
      (∫⁻ z, ‖FA g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ ^ (2 : ℝ) ∂(μ.prod (μ.prod (μ.prod μ)))) ^
          (1 / (2 : ℝ)) *
        (∫⁻ z, ‖FB g z.1 z.2.1 z.2.2.1 z.2.2.2‖ₑ ^ (2 : ℝ) ∂(μ.prod (μ.prod (μ.prod μ)))) ^
          (1 / (2 : ℝ)) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two mA.aemeasurable
      mB.aemeasurable
  have hA := lintegral_FA μ g hg
  have hB := lintegral_FB μ g hg
  have e : ∀ i j k, eLpNorm (g i j k) 2 μ = (∫⁻ y, sq2 (g i j k) y ∂μ) ^ (1 / (2 : ℝ)) :=
    fun i j k => eLp2 μ (hg i j k)
  have hr : ∀ x y : ℝ≥0∞, (x * y) ^ (1 / (2 : ℝ)) = x ^ (1 / (2 : ℝ)) * y ^ (1 / (2 : ℝ)) :=
    fun x y => ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [hA, hB]
  simp only [Fin.prod_univ_two, e, hr]
  ring

/-- **Lemma 4.8, the mixed cube estimate**: `|Λ(g)| ≤ ∏_ω ‖g_ω‖_{L²(μ)}`. -/
theorem cube_L2 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hg : ∀ i j k, Measurable (g i j k)) :
    ‖cubeForm μ g‖ₑ ≤ ∏ i, ∏ j, ∏ k, eLpNorm (g i j k) 2 μ :=
  (enorm_integral_le_lintegral_enorm _).trans (lintegral_cube_le μ g hg)

theorem cubeTerm_measurable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ)
    (hg : ∀ i j k, Measurable (g i j k)) : Measurable (cubeTerm g) := by
  have h000 := hg 0 0 0
  have h100 := hg 1 0 0
  have h010 := hg 0 1 0
  have h001 := hg 0 0 1
  have h110 := hg 1 1 0
  have h101 := hg 1 0 1
  have h011 := hg 0 1 1
  have h111 := hg 1 1 1
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold cubeTerm FA FB
  fun_prop

/-- **Integrability**: with all eight functions in `L²`, the cube integrand is integrable. -/
theorem cubeTerm_integrable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ)
    (hg : ∀ i j k, Measurable (g i j k)) (hfin : ∀ i j k, eLpNorm (g i j k) 2 μ < ∞) :
    Integrable (cubeTerm g) (μ.prod (μ.prod (μ.prod μ))) := by
  refine ⟨(cubeTerm_measurable g hg).aestronglyMeasurable, ?_⟩
  show ∫⁻ z, ‖cubeTerm g z‖ₑ ∂(μ.prod (μ.prod (μ.prod μ))) < ∞
  refine (lintegral_cube_le μ g hg).trans_lt ?_
  exact ENNReal.prod_lt_top fun i _ => ENNReal.prod_lt_top fun j _ =>
    ENNReal.prod_lt_top fun k _ => hfin i j k

/-- Replace the function at one vertex. -/
def upd (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (ω : Fin 2 × Fin 2 × Fin 2) (f : G → ℂ) :
    Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j k => if (i, j, k) = ω then f else g i j k

/-- The integrand is additive in each vertex. -/
theorem cubeTerm_upd_sub (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (ω : Fin 2 × Fin 2 × Fin 2)
    (f f' : G → ℂ) (z : G × G × G × G) :
    cubeTerm (upd g ω (f - f')) z = cubeTerm (upd g ω f) z - cubeTerm (upd g ω f') z := by
  obtain ⟨i, j, k⟩ := ω
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cubeTerm, FA, FB, upd, map_sub] <;> ring

theorem upd_measurable {g : Fin 2 → Fin 2 → Fin 2 → G → ℂ} (hg : ∀ i j k, Measurable (g i j k))
    (ω : Fin 2 × Fin 2 × Fin 2) {f : G → ℂ} (hf : Measurable f) :
    ∀ i j k, Measurable (upd g ω f i j k) := by
  intro i j k
  unfold upd
  split_ifs
  · exact hf
  · exact hg i j k

theorem upd_finite {g : Fin 2 → Fin 2 → Fin 2 → G → ℂ} (hg : ∀ i j k, eLpNorm (g i j k) 2 μ < ∞)
    (ω : Fin 2 × Fin 2 × Fin 2) {f : G → ℂ} (hf : eLpNorm f 2 μ < ∞) :
    ∀ i j k, eLpNorm (upd g ω f i j k) 2 μ < ∞ := by
  intro i j k
  unfold upd
  split_ifs
  · exact hf
  · exact hg i j k

/-- **Lemma 4.8, continuity in `L²`**: changing the function at one vertex from `f'` to `f`
changes the cube form by at most `‖f - f'‖₂` times the other seven norms. -/
theorem cube_lipschitz (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hg : ∀ i j k, Measurable (g i j k))
    (hfin : ∀ i j k, eLpNorm (g i j k) 2 μ < ∞) (ω : Fin 2 × Fin 2 × Fin 2) {f f' : G → ℂ}
    (hf : Measurable f) (hf' : Measurable f') (hff : eLpNorm f 2 μ < ∞)
    (hff' : eLpNorm f' 2 μ < ∞) :
    ‖cubeForm μ (upd g ω f) - cubeForm μ (upd g ω f')‖ₑ ≤
      ∏ i, ∏ j, ∏ k, eLpNorm (upd g ω (f - f') i j k) 2 μ := by
  have e : cubeForm μ (upd g ω f) - cubeForm μ (upd g ω f') = cubeForm μ (upd g ω (f - f')) := by
    unfold cubeForm
    rw [← integral_sub (cubeTerm_integrable μ _ (upd_measurable hg ω hf) (upd_finite μ hfin ω hff))
      (cubeTerm_integrable μ _ (upd_measurable hg ω hf') (upd_finite μ hfin ω hff'))]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun z =>
      cubeTerm_upd_sub g ω f f' z)).symm
  rw [e]
  exact cube_L2 μ _ (upd_measurable hg ω (hf.sub hf'))

/-- `‖g‖_U⁸ ≤ ‖g‖₂⁸`. -/
theorem gowers_le_L2 (f : G → ℂ) (hf : Measurable f) :
    ‖gowers8 μ f‖ₑ ≤ eLpNorm f 2 μ ^ 8 := by
  have h := cube_L2 μ (fun _ _ _ => f) fun _ _ _ => hf
  refine h.trans (le_of_eq ?_)
  simp only [Fin.prod_univ_two]
  ring

end

/-- **Lemma 4.8 on the circle `T₁₆` with its probability Haar measure.**  The measurability
instances are those of the Borel structure on `AddCircle 16`. -/
theorem cube_L2_circle [Fact ((0 : ℝ) < 16)] [MeasurableAdd₂ (AddCircle (16 : ℝ))]
    [MeasurableNeg (AddCircle (16 : ℝ))] [MeasurableSub₂ (AddCircle (16 : ℝ))]
    [(AddCircle.haarAddCircle (T := (16 : ℝ))).IsNegInvariant]
    (g : Fin 2 → Fin 2 → Fin 2 → AddCircle (16 : ℝ) → ℂ) (hg : ∀ i j k, Measurable (g i j k)) :
    ‖cubeForm AddCircle.haarAddCircle g‖ₑ ≤
      ∏ i, ∏ j, ∏ k, eLpNorm (g i j k) 2 AddCircle.haarAddCircle :=
  cube_L2 _ g hg

end OpenAI086.Manuscript.Cube

#print axioms OpenAI086.Manuscript.Cube.cube_L2
#print axioms OpenAI086.Manuscript.Cube.gowers_le_L2
