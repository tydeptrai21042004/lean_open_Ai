import OpenAI086.Manuscript.Lemma48

/-!
# Lemma 4.8 of the manuscript (pp. 22–23): the cube Cauchy–Schwarz inequality

This file proves the seminorm part of Lemma 4.8 for bounded measurable vertex functions on an
abelian group `G` with a finite translation-invariant measure `μ` (for the paper: the circle
`T₁₆` with its probability Haar measure, where the cube norm is only used for bounded functions).

* `cubeForm_faces` — in the first direction the form factors through its two faces:
  with `w = (h₂, h₃)`,
  `Λ(g) = ∫ A(w) B(w) dw`,  `A(w) = ∫ P_w`,  `B(w) = ∫ Q_w`,
  where `P_w` holds the four vertices with `ω₁ = 0` and `Q_w` the four with `ω₁ = 1`.
* `cubeForm_D1_zero`, `enorm_cubeForm_D1_zero/one` — doubling a face gives `∫ |A|²`,
  resp. `∫ |B|²` (this is the paper's "eighth power as an integral of squared absolute values").
* `cs_dir1`, `cs_dir2`, `cs_dir3` — one Cauchy–Schwarz step in each direction; directions 2 and 3
  come from direction 1 by permuting the variables `h₁, h₂, h₃` (`cubeForm_swap12`,
  `cubeForm_swap13`).
* `gowers_cauchy_schwarz` — **Lemma 4.8, the displayed inequality on p. 23**:
  `|Λ(g)| ≤ ∏_ω ‖g_ω‖_U`, with `‖f‖_U = (‖f‖_U⁸)^{1/8}` and `‖f‖_U⁸ = gowers8 μ f`.
* `gowers8_nonneg` — `‖f‖_U⁸` is a nonnegative real number.

Not yet here: the triangle inequality (expand the cube of `f + g`).
-/

namespace OpenAI086.Manuscript.Cube

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G]

/-! ### The two faces in the first direction -/

/-- The four vertices with `ω₁ = 0`, as a function of `x`, with `w = (h₂, h₃)`. -/
def P (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) (x : G) : ℂ :=
  g 0 0 0 x * conj (g 0 1 0 (x + w.1)) * conj (g 0 0 1 (x + w.2)) * g 0 1 1 (x + w.1 + w.2)

/-- The four vertices with `ω₁ = 1`, as a function of `y = x + h₁`. -/
def Q (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) (y : G) : ℂ :=
  conj (g 1 0 0 y) * g 1 1 0 (y + w.1) * g 1 0 1 (y + w.2) * conj (g 1 1 1 (y + w.1 + w.2))

/-- The face integrals. -/
def A (μ : Measure G) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) : ℂ := ∫ x, P g w x ∂μ

def B (μ : Measure G) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) : ℂ := ∫ y, Q g w y ∂μ

/-- The integrand after moving `w` to the front. -/
def φ (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (u : (G × G) × G × G) : ℂ :=
  P g u.1 u.2.1 * Q g u.1 (u.2.1 + u.2.2)

theorem cubeTerm_split (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x h₁ : G) (w : G × G) :
    cubeTerm g (x, h₁, w) = P g w x * Q g w (x + h₁) := by
  simp only [cubeTerm, FA, FB, P, Q]
  ring

/-- `(x, h₁, w) ↦ (w, x, h₁)`. -/
def rot : G × G × (G × G) ≃ᵐ (G × G) × G × G where
  toFun z := (z.2.2, z.1, z.2.1)
  invFun u := (u.2.1, u.2.2, u.1)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    exact (show Measurable fun z : G × G × (G × G) => (z.2.2, z.1, z.2.1) by fun_prop)
  measurable_invFun := by
    exact (show Measurable fun u : (G × G) × G × G => (u.2.1, u.2.2, u.1) by fun_prop)

/-! ### Bounds and measurability -/

theorem norm4_le {a b c d : ℂ} {C : ℝ} (hC : 0 ≤ C) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C)
    (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ C) : ‖a * b * c * d‖ ≤ C ^ 4 := by
  rw [norm_mul, norm_mul, norm_mul]
  have h := mul_le_mul (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hC) hc (norm_nonneg _)
    (mul_nonneg hC hC)) hd (norm_nonneg _) (mul_nonneg (mul_nonneg hC hC) hC)
  calc _ ≤ C * C * C * C := h
    _ = C ^ 4 := by ring

theorem norm_conj_le {z : ℂ} {C : ℝ} (h : ‖z‖ ≤ C) : ‖conj z‖ ≤ C := by
  rw [Complex.norm_conj]
  exact h

section bounds

variable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) {C : ℝ} (hC : 0 ≤ C)
  (hb : ∀ i j k x, ‖g i j k x‖ ≤ C)
include hC hb

theorem P_bound (w : G × G) (x : G) : ‖P g w x‖ ≤ C ^ 4 :=
  norm4_le hC (hb _ _ _ _) (norm_conj_le (hb _ _ _ _)) (norm_conj_le (hb _ _ _ _)) (hb _ _ _ _)

theorem Q_bound (w : G × G) (y : G) : ‖Q g w y‖ ≤ C ^ 4 :=
  norm4_le hC (norm_conj_le (hb _ _ _ _)) (hb _ _ _ _) (hb _ _ _ _) (norm_conj_le (hb _ _ _ _))

theorem φ_bound (u : (G × G) × G × G) : ‖φ g u‖ ≤ C ^ 4 * C ^ 4 := by
  unfold φ
  rw [norm_mul]
  exact mul_le_mul (P_bound g hC hb _ _) (Q_bound g hC hb _ _) (norm_nonneg _)
    (pow_nonneg hC 4)

end bounds

section meas

variable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hm : ∀ i j k, Measurable (g i j k))
include hm

theorem P_measurable₂ : Measurable fun p : (G × G) × G => P g p.1 p.2 := by
  have h000 := hm 0 0 0
  have h010 := hm 0 1 0
  have h001 := hm 0 0 1
  have h011 := hm 0 1 1
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold P
  fun_prop

theorem Q_measurable₂ : Measurable fun p : (G × G) × G => Q g p.1 p.2 := by
  have h100 := hm 1 0 0
  have h110 := hm 1 1 0
  have h101 := hm 1 0 1
  have h111 := hm 1 1 1
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold Q
  fun_prop

theorem φ_measurable : Measurable (φ g) := by
  have hP := P_measurable₂ g hm
  have hQ := Q_measurable₂ g hm
  have h1 : Measurable fun u : (G × G) × G × G => P g u.1 u.2.1 :=
    hP.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun u : (G × G) × G × G => Q g u.1 (u.2.1 + u.2.2) :=
    hQ.comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)))
  exact h1.mul h2

theorem P_measurable (w : G × G) : Measurable (P g w) :=
  (P_measurable₂ g hm).comp (measurable_const.prodMk measurable_id)

theorem Q_measurable (w : G × G) : Measurable (Q g w) :=
  (Q_measurable₂ g hm).comp (measurable_const.prodMk measurable_id)

variable (μ : Measure G) [SFinite μ]

theorem A_measurable : Measurable (A μ g) :=
  (StronglyMeasurable.integral_prod_right' (ν := μ)
    (P_measurable₂ g hm).stronglyMeasurable).measurable

theorem B_measurable : Measurable (B μ g) :=
  (StronglyMeasurable.integral_prod_right' (ν := μ)
    (Q_measurable₂ g hm).stronglyMeasurable).measurable

end meas

/-! ### The face formula -/

variable (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]

theorem rot_measurePreserving :
    MeasurePreserving (rot (G := G)) (μ.prod (μ.prod (μ.prod μ)))
      ((μ.prod μ).prod (μ.prod μ)) := by
  have h := (Measure.measurePreserving_swap (μ := μ.prod μ) (ν := μ.prod μ)).comp
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ μ (μ.prod μ)))
  exact h

theorem A_bound (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i j k x, ‖g i j k x‖ ≤ C) (w : G × G) :
    ‖A μ g w‖ ≤ C ^ 4 * μ.real Set.univ :=
  norm_integral_le_of_norm_le_const (ae_of_all _ fun x => P_bound g hC hb w x)

theorem B_bound (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i j k x, ‖g i j k x‖ ≤ C) (w : G × G) :
    ‖B μ g w‖ ≤ C ^ 4 * μ.real Set.univ :=
  norm_integral_le_of_norm_le_const (ae_of_all _ fun y => Q_bound g hC hb w y)

/-- **The face formula**: `Λ(g) = ∫_w A(w) B(w)`. -/
theorem cubeForm_faces (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hm : ∀ i j k, Measurable (g i j k))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i j k x, ‖g i j k x‖ ≤ C) :
    cubeForm μ g = ∫ w, A μ g w * B μ g w ∂(μ.prod μ) := by
  have hφm := φ_measurable g hm
  have hφi : Integrable (φ g) ((μ.prod μ).prod (μ.prod μ)) :=
    Integrable.of_bound hφm.aestronglyMeasurable (C ^ 4 * C ^ 4)
      (ae_of_all _ fun u => φ_bound g hC hb u)
  have inner : ∀ w : G × G, ∫ v, φ g (w, v) ∂(μ.prod μ) = A μ g w * B μ g w := by
    intro w
    have hvi : Integrable (fun v : G × G => φ g (w, v)) (μ.prod μ) :=
      Integrable.of_bound (hφm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (C ^ 4 * C ^ 4) (ae_of_all _ fun v => φ_bound g hC hb (w, v))
    calc ∫ v, φ g (w, v) ∂(μ.prod μ)
        = ∫ x, ∫ h, φ g (w, (x, h)) ∂μ ∂μ := integral_prod _ hvi
      _ = ∫ x, P g w x * B μ g w ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          show ∫ h, P g w x * Q g w (x + h) ∂μ = P g w x * ∫ y, Q g w y ∂μ
          rw [integral_const_mul, integral_add_left_eq_self (Q g w) x]
      _ = A μ g w * B μ g w := integral_mul_const _ _
  calc cubeForm μ g
      = ∫ z, φ g (rot z) ∂(μ.prod (μ.prod (μ.prod μ))) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        obtain ⟨x, h₁, w⟩ := z
        exact cubeTerm_split g x h₁ w
    _ = ∫ u, φ g u ∂((μ.prod μ).prod (μ.prod μ)) :=
        (rot_measurePreserving μ).integral_comp' (φ g)
    _ = ∫ w, ∫ v, φ g (w, v) ∂(μ.prod μ) ∂(μ.prod μ) := integral_prod _ hφi
    _ = ∫ w, A μ g w * B μ g w ∂(μ.prod μ) :=
        integral_congr_ae (ae_of_all _ fun w => inner w)

/-! ### Doubling a face -/

/-- Put the face `ω₁ = a` on both sides. -/
def D1 (a : Fin 2) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun _ j k => g a j k

theorem Q_D1_zero (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) (y : G) :
    Q (D1 0 g) w y = conj (P g w y) := by
  first
  | (simp only [Q, P, D1, map_mul, Complex.conj_conj]; done)
  | (simp only [Q, P, D1, map_mul, Complex.conj_conj]; ring)

theorem P_D1_one (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) (x : G) :
    P (D1 1 g) w x = conj (Q g w x) := by
  first
  | (simp only [Q, P, D1, map_mul, Complex.conj_conj]; done)
  | (simp only [Q, P, D1, map_mul, Complex.conj_conj]; ring)

theorem B_D1_zero (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) :
    B μ (D1 0 g) w = conj (A μ g w) :=
  calc B μ (D1 0 g) w = ∫ y, conj (P g w y) ∂μ :=
        integral_congr_ae (ae_of_all _ fun y => Q_D1_zero g w y)
    _ = conj (A μ g w) := integral_conj

theorem A_D1_one (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (w : G × G) :
    A μ (D1 1 g) w = conj (B μ g w) :=
  calc A μ (D1 1 g) w = ∫ x, conj (Q g w x) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => P_D1_one g w x)
    _ = conj (B μ g w) := integral_conj

/-- `∫ F · conj F = ∫ |F|²`, as a complex number. -/
theorem integral_mul_conj {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℂ) :
    ∫ w, F w * conj (F w) ∂ν = ((∫ w, ‖F w‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show F w * conj (F w) = ((‖F w‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.mul_conj', Complex.ofReal_pow]

/-- `|∫ F · conj F| = ∫⁻ |F|²` for bounded measurable `F` on a finite measure space. -/
theorem enorm_integral_mul_conj {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {F : X → ℂ} (hF : Measurable F) (M : ℝ) (hM : ∀ w, ‖F w‖ ≤ M) :
    ‖∫ w, F w * conj (F w) ∂ν‖ₑ = ∫⁻ w, ‖F w‖ₑ ^ (2 : ℝ) ∂ν := by
  have hint : Integrable (fun w => ‖F w‖ ^ 2) ν := by
    refine Integrable.of_bound (hF.norm.pow_const 2).aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM w) 2
  have hnn : 0 ≤ ∫ w, ‖F w‖ ^ 2 ∂ν := integral_nonneg fun w => sq_nonneg _
  rw [integral_mul_conj, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w => sq_nonneg _)]
  refine lintegral_congr fun w => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two]

section double

variable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hm : ∀ i j k, Measurable (g i j k)) {C : ℝ}
  (hC : 0 ≤ C) (hb : ∀ i j k x, ‖g i j k x‖ ≤ C)
include hm hC hb

theorem cubeForm_D1_zero_eq :
    cubeForm μ (D1 0 g) = ∫ w, A μ g w * conj (A μ g w) ∂(μ.prod μ) := by
  rw [cubeForm_faces μ (D1 0 g) (fun _ j k => hm 0 j k) hC (fun _ j k => hb 0 j k)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show A μ (D1 0 g) w * B μ (D1 0 g) w = A μ g w * conj (A μ g w)
  rw [B_D1_zero]
  rfl

/-- **The doubled face is a nonnegative real number**: `Λ(D₁⁰ g) = ∫ |A|²`. -/
theorem cubeForm_D1_zero :
    cubeForm μ (D1 0 g) = ((∫ w, ‖A μ g w‖ ^ 2 ∂(μ.prod μ) : ℝ) : ℂ) := by
  rw [cubeForm_D1_zero_eq μ g hm hC hb, integral_mul_conj]

theorem enorm_cubeForm_D1_zero :
    ‖cubeForm μ (D1 0 g)‖ₑ = ∫⁻ w, ‖A μ g w‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) := by
  rw [cubeForm_D1_zero_eq μ g hm hC hb]
  exact enorm_integral_mul_conj _ (A_measurable g hm μ) _ (A_bound μ g hC hb)

theorem enorm_cubeForm_D1_one :
    ‖cubeForm μ (D1 1 g)‖ₑ = ∫⁻ w, ‖B μ g w‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) := by
  have e : cubeForm μ (D1 1 g) = ∫ w, B μ g w * conj (B μ g w) ∂(μ.prod μ) := by
    rw [cubeForm_faces μ (D1 1 g) (fun _ j k => hm 1 j k) hC (fun _ j k => hb 1 j k)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show A μ (D1 1 g) w * B μ (D1 1 g) w = B μ g w * conj (B μ g w)
    rw [A_D1_one]
    exact mul_comm _ _
  rw [e]
  exact enorm_integral_mul_conj _ (B_measurable g hm μ) _ (B_bound μ g hC hb)

/-- **One Cauchy–Schwarz step in the first direction.** -/
theorem cs_dir1 :
    ‖cubeForm μ g‖ₑ ≤
      ‖cubeForm μ (D1 0 g)‖ₑ ^ (1 / 2 : ℝ) * ‖cubeForm μ (D1 1 g)‖ₑ ^ (1 / 2 : ℝ) := by
  rw [enorm_cubeForm_D1_zero μ g hm hC hb, enorm_cubeForm_D1_one μ g hm hC hb,
    cubeForm_faces μ g hm hC hb]
  have hA := (A_measurable g hm μ).enorm
  have hB := (B_measurable g hm μ).enorm
  calc ‖∫ w, A μ g w * B μ g w ∂(μ.prod μ)‖ₑ
      ≤ ∫⁻ w, ‖A μ g w * B μ g w‖ₑ ∂(μ.prod μ) := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ w, ((fun w => ‖A μ g w‖ₑ) * fun w => ‖B μ g w‖ₑ) w ∂(μ.prod μ) :=
        lintegral_congr fun w => enorm_mul _ _
    _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
        hA.aemeasurable hB.aemeasurable

end double

/-! ### The other two directions, by permuting `h₁, h₂, h₃` -/

/-- Exchange the first two cube coordinates. -/
def swap12 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j k => g j i k

/-- Exchange the first and third cube coordinates. -/
def swap13 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j k => g k j i

/-- Faces in the second and third directions. -/
def D2 (b : Fin 2) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i _ k => g i b k

def D3 (c : Fin 2) (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j _ => g i j c

theorem cubeTerm_swap12 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x h₁ h₂ h₃ : G) :
    cubeTerm (swap12 g) (x, h₂, h₁, h₃) = cubeTerm g (x, h₁, h₂, h₃) := by
  show FA (swap12 g) x h₂ h₁ h₃ * FB (swap12 g) x h₂ h₁ h₃ =
    FA g x h₁ h₂ h₃ * FB g x h₁ h₂ h₃
  simp only [FA, FB, swap12]
  have e : x + h₂ + h₁ = x + h₁ + h₂ := add_right_comm _ _ _
  rw [e]
  ring

theorem cubeTerm_swap13 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (x h₁ h₂ h₃ : G) :
    cubeTerm (swap13 g) (x, h₃, h₂, h₁) = cubeTerm g (x, h₁, h₂, h₃) := by
  show FA (swap13 g) x h₃ h₂ h₁ * FB (swap13 g) x h₃ h₂ h₁ =
    FA g x h₁ h₂ h₃ * FB g x h₁ h₂ h₃
  simp only [FA, FB, swap13]
  have e4 : x + h₃ + h₂ + h₁ = x + h₁ + h₂ + h₃ := by abel
  have e1 : x + h₃ + h₂ = x + h₂ + h₃ := add_right_comm _ _ _
  have e2 : x + h₃ + h₁ = x + h₁ + h₃ := add_right_comm _ _ _
  have e3 : x + h₂ + h₁ = x + h₁ + h₂ := add_right_comm _ _ _
  rw [e4, e1, e2, e3]
  ring

/-- `(x, h₁, h₂, h₃) ↦ (x, h₂, h₁, h₃)`. -/
def sig12 : G × G × G × G ≃ᵐ G × G × G × G where
  toFun z := (z.1, z.2.2.1, z.2.1, z.2.2.2)
  invFun z := (z.1, z.2.2.1, z.2.1, z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    exact (show Measurable fun z : G × G × G × G => (z.1, z.2.2.1, z.2.1, z.2.2.2) by fun_prop)
  measurable_invFun := by
    exact (show Measurable fun z : G × G × G × G => (z.1, z.2.2.1, z.2.1, z.2.2.2) by fun_prop)

/-- `(x, h₁, h₂, h₃) ↦ (x, h₃, h₂, h₁)`. -/
def sig13 : G × G × G × G ≃ᵐ G × G × G × G where
  toFun z := (z.1, z.2.2.2, z.2.2.1, z.2.1)
  invFun z := (z.1, z.2.2.2, z.2.2.1, z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    exact (show Measurable fun z : G × G × G × G => (z.1, z.2.2.2, z.2.2.1, z.2.1) by fun_prop)
  measurable_invFun := by
    exact (show Measurable fun z : G × G × G × G => (z.1, z.2.2.2, z.2.2.1, z.2.1) by fun_prop)

section perm

variable (ν : Measure G) [SFinite ν]

theorem tau12_measurePreserving :
    MeasurePreserving (fun p : G × G × G => (p.2.1, p.1, p.2.2)) (ν.prod (ν.prod ν))
      (ν.prod (ν.prod ν)) := by
  have h := (measurePreserving_prodAssoc ν ν ν).comp
    (((Measure.measurePreserving_swap (μ := ν) (ν := ν)).prod (MeasurePreserving.id ν)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc ν ν ν)))
  exact h

theorem s23_measurePreserving :
    MeasurePreserving (fun p : G × G × G => (p.1, p.2.2, p.2.1)) (ν.prod (ν.prod ν))
      (ν.prod (ν.prod ν)) := by
  have h := (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := ν) (ν := ν))
  exact h

theorem tau13_measurePreserving :
    MeasurePreserving (fun p : G × G × G => (p.2.2, p.2.1, p.1)) (ν.prod (ν.prod ν))
      (ν.prod (ν.prod ν)) := by
  have h := (s23_measurePreserving ν).comp
    ((tau12_measurePreserving ν).comp (s23_measurePreserving ν))
  exact h

theorem sig12_measurePreserving :
    MeasurePreserving (sig12 (G := G)) (ν.prod (ν.prod (ν.prod ν)))
      (ν.prod (ν.prod (ν.prod ν))) := by
  have h := (MeasurePreserving.id ν).prod (tau12_measurePreserving ν)
  exact h

theorem sig13_measurePreserving :
    MeasurePreserving (sig13 (G := G)) (ν.prod (ν.prod (ν.prod ν)))
      (ν.prod (ν.prod (ν.prod ν))) := by
  have h := (MeasurePreserving.id ν).prod (tau13_measurePreserving ν)
  exact h

theorem cubeForm_swap12 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) :
    cubeForm ν (swap12 g) = cubeForm ν g := by
  unfold cubeForm
  rw [← (sig12_measurePreserving ν).integral_comp' (cubeTerm (swap12 g))]
  exact integral_congr_ae (ae_of_all _ fun z => cubeTerm_swap12 g z.1 z.2.1 z.2.2.1 z.2.2.2)

theorem cubeForm_swap13 (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) :
    cubeForm ν (swap13 g) = cubeForm ν g := by
  unfold cubeForm
  rw [← (sig13_measurePreserving ν).integral_comp' (cubeTerm (swap13 g))]
  exact integral_congr_ae (ae_of_all _ fun z => cubeTerm_swap13 g z.1 z.2.1 z.2.2.1 z.2.2.2)

end perm

section steps

variable (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hm : ∀ i j k, Measurable (g i j k)) {C : ℝ}
  (hC : 0 ≤ C) (hb : ∀ i j k x, ‖g i j k x‖ ≤ C)
include hm hC hb

/-- **One Cauchy–Schwarz step in the second direction.** -/
theorem cs_dir2 :
    ‖cubeForm μ g‖ₑ ≤
      ‖cubeForm μ (D2 0 g)‖ₑ ^ (1 / 2 : ℝ) * ‖cubeForm μ (D2 1 g)‖ₑ ^ (1 / 2 : ℝ) := by
  have h := cs_dir1 μ (swap12 g) (fun i j k => hm j i k) hC (fun i j k => hb j i k)
  have e0 : cubeForm μ (D1 0 (swap12 g)) = cubeForm μ (D2 0 g) := cubeForm_swap12 μ (D2 0 g)
  have e1 : cubeForm μ (D1 1 (swap12 g)) = cubeForm μ (D2 1 g) := cubeForm_swap12 μ (D2 1 g)
  rw [cubeForm_swap12 μ g, e0, e1] at h
  exact h

/-- **One Cauchy–Schwarz step in the third direction.** -/
theorem cs_dir3 :
    ‖cubeForm μ g‖ₑ ≤
      ‖cubeForm μ (D3 0 g)‖ₑ ^ (1 / 2 : ℝ) * ‖cubeForm μ (D3 1 g)‖ₑ ^ (1 / 2 : ℝ) := by
  have h := cs_dir1 μ (swap13 g) (fun i j k => hm k j i) hC (fun i j k => hb k j i)
  have e0 : cubeForm μ (D1 0 (swap13 g)) = cubeForm μ (D3 0 g) := cubeForm_swap13 μ (D3 0 g)
  have e1 : cubeForm μ (D1 1 (swap13 g)) = cubeForm μ (D3 1 g) := cubeForm_swap13 μ (D3 1 g)
  rw [cubeForm_swap13 μ g, e0, e1] at h
  exact h

end steps

/-! ### Iterating -/

theorem half_step {x y z : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (h : x ≤ y ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ)) : x ^ r ≤ y ^ (r / 2) * z ^ (r / 2) := by
  have e : r / 2 = 1 / 2 * r := by ring
  rw [e, ENNReal.rpow_mul, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hr]
  exact ENNReal.rpow_le_rpow h hr

/-- **Lemma 4.8, cube Cauchy–Schwarz** (p. 23): for bounded measurable vertex functions,
`|Λ(g)| ≤ ∏_ω ‖g_ω‖_U`, where `‖f‖_U = |gowers8 μ f|^{1/8}`. -/
theorem gowers_cauchy_schwarz (g : Fin 2 → Fin 2 → Fin 2 → G → ℂ)
    (hm : ∀ i j k, Measurable (g i j k)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i j k x, ‖g i j k x‖ ≤ C) :
    ‖cubeForm μ g‖ₑ ≤ ∏ a, ∏ b, ∏ c, ‖gowers8 μ (g a b c)‖ₑ ^ ((1 : ℝ) / 8) := by
  have c1 := cs_dir1 μ g hm hC hb
  have c2 : ∀ a : Fin 2, ‖cubeForm μ (D1 a g)‖ₑ ^ (1 / 2 : ℝ) ≤
      ‖cubeForm μ (D2 0 (D1 a g))‖ₑ ^ (1 / 2 / 2 : ℝ) *
        ‖cubeForm μ (D2 1 (D1 a g))‖ₑ ^ (1 / 2 / 2 : ℝ) := fun a =>
    half_step (by norm_num)
      (cs_dir2 μ (D1 a g) (fun _ j k => hm a j k) hC (fun _ j k => hb a j k))
  have c3 : ∀ a b : Fin 2, ‖cubeForm μ (D2 b (D1 a g))‖ₑ ^ (1 / 2 / 2 : ℝ) ≤
      ‖gowers8 μ (g a b 0)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) *
        ‖gowers8 μ (g a b 1)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) := fun a b =>
    half_step (by norm_num)
      (cs_dir3 μ (D2 b (D1 a g)) (fun _ _ k => hm a b k) hC (fun _ _ k => hb a b k))
  have e8 : ((1 : ℝ) / 8) = 1 / 2 / 2 / 2 := by norm_num
  rw [e8]
  calc ‖cubeForm μ g‖ₑ
      ≤ ‖cubeForm μ (D1 0 g)‖ₑ ^ (1 / 2 : ℝ) * ‖cubeForm μ (D1 1 g)‖ₑ ^ (1 / 2 : ℝ) := c1
    _ ≤ (‖cubeForm μ (D2 0 (D1 0 g))‖ₑ ^ (1 / 2 / 2 : ℝ) *
          ‖cubeForm μ (D2 1 (D1 0 g))‖ₑ ^ (1 / 2 / 2 : ℝ)) *
        (‖cubeForm μ (D2 0 (D1 1 g))‖ₑ ^ (1 / 2 / 2 : ℝ) *
          ‖cubeForm μ (D2 1 (D1 1 g))‖ₑ ^ (1 / 2 / 2 : ℝ)) := mul_le_mul' (c2 0) (c2 1)
    _ ≤ ((‖gowers8 μ (g 0 0 0)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) *
            ‖gowers8 μ (g 0 0 1)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ)) *
          (‖gowers8 μ (g 0 1 0)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) *
            ‖gowers8 μ (g 0 1 1)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ))) *
        ((‖gowers8 μ (g 1 0 0)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) *
            ‖gowers8 μ (g 1 0 1)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ)) *
          (‖gowers8 μ (g 1 1 0)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) *
            ‖gowers8 μ (g 1 1 1)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ))) :=
        mul_le_mul' (mul_le_mul' (c3 0 0) (c3 0 1)) (mul_le_mul' (c3 1 0) (c3 1 1))
    _ = ∏ a, ∏ b, ∏ c, ‖gowers8 μ (g a b c)‖ₑ ^ (1 / 2 / 2 / 2 : ℝ) := by
        first
        | (simp only [Fin.prod_univ_two]; done)
        | (simp only [Fin.prod_univ_two]; ring)

/-- **Lemma 4.8, nonnegativity**: `‖f‖_U⁸ = ∫ |A|²` is a nonnegative real number. -/
theorem gowers8_eq_integral (f : G → ℂ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) :
    gowers8 μ f = ((∫ w, ‖A μ (fun _ _ _ => f) w‖ ^ 2 ∂(μ.prod μ) : ℝ) : ℂ) :=
  cubeForm_D1_zero μ (fun _ _ _ => f) (fun _ _ _ => hf) hC (fun _ _ _ => hb)

theorem gowers8_nonneg (f : G → ℂ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) :
    ∃ r : ℝ, 0 ≤ r ∧ gowers8 μ f = r :=
  ⟨∫ w, ‖A μ (fun _ _ _ => f) w‖ ^ 2 ∂(μ.prod μ), integral_nonneg fun w => sq_nonneg _,
    gowers8_eq_integral μ f hf hC hb⟩

end

/-- **Lemma 4.8 on `T₁₆`**: cube Cauchy–Schwarz for bounded measurable functions on the circle
with its probability Haar measure. -/
theorem gowers_cauchy_schwarz_circle [Fact ((0 : ℝ) < 16)]
    [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
    [MeasurableSub₂ (AddCircle (16 : ℝ))]
    (g : Fin 2 → Fin 2 → Fin 2 → AddCircle (16 : ℝ) → ℂ) (hm : ∀ i j k, Measurable (g i j k))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i j k x, ‖g i j k x‖ ≤ C) :
    ‖cubeForm AddCircle.haarAddCircle g‖ₑ ≤
      ∏ a, ∏ b, ∏ c, ‖gowers8 AddCircle.haarAddCircle (g a b c)‖ₑ ^ ((1 : ℝ) / 8) :=
  gowers_cauchy_schwarz _ g hm hC hb

end OpenAI086.Manuscript.Cube

#print axioms OpenAI086.Manuscript.Cube.gowers_cauchy_schwarz
#print axioms OpenAI086.Manuscript.Cube.gowers8_nonneg
