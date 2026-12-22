import OpenAI086.Manuscript.KernelFourier

/-!
# Lemma 4.6, first assertion (pp. 21–22): the bilinear form norm is at most `C A_r`

For a term `ψ_a(y_a) ψ_b(y_b) Q(t)` of (4), the paper puts
`A_r = sup_ξ |∫ Q(r u) ζ(u) e(-ξu) du|` and shows that the local form in the slots `a, b` has norm
at most `C A_r`, by expanding the kernel in a Fourier series and applying Plancherel to the
remaining convolution.  Here this is done on `T₁₆`, where the convolution is diagonal in the
Fourier basis and Parseval's identity is exact:

* `conv_coeff` — `H(x) = ∫ G(x+mt) K(t) dt` has coefficients `Ĝ(n) K̂(-nm)`;
* `l2_le` — comparing Fourier coefficients compares `L²` norms (Parseval);
* `conv_bound` — `|∫∫ K(t) F(x+jt) G(x+it)| ≤ sup|K̂| ‖F‖₂ ‖G‖₂`;
* `mode_conv` — the same with a kernel mode `e(m₁x)e(m₂t)`: the mode only modulates `F` and shifts
  the frequency of `K`;
* `lemma_4_6_first` — **the first assertion of Lemma 4.6**, for an admissible kernel on any
  interval: `|H_I| ≤ 16 Cq² D · A_r · ‖f_a‖_{2,I} ‖f_b‖_{2,I}`.

The bounded factors `ψ_a, ψ_b` are absorbed in `f_a, f_b`.
-/

namespace OpenAI086.Manuscript.VonNeumann

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Real

noncomputable section

variable [Fact ((0 : ℝ) < 16)]

/-- The circle `T₁₆`. -/
abbrev T16 := AddCircle (16 : ℝ)

/-- Its probability Haar measure. -/
abbrev hm : Measure T16 := AddCircle.haarAddCircle

/-! ### Characters -/

theorem fr_add (n : ℤ) (x y : T16) :
    (fourier n (x + y) : ℂ) = fourier n x * fourier n y := by
  show ((AddCircle.toCircle (n • (x + y)) : Circle) : ℂ) =
    ((AddCircle.toCircle (n • x) : Circle) : ℂ) * ((AddCircle.toCircle (n • y) : Circle) : ℂ)
  rw [smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fr_smul (n m : ℤ) (x : T16) : (fourier n (m • x) : ℂ) = fourier (n * m) x := by
  show ((AddCircle.toCircle (n • m • x) : Circle) : ℂ) =
    ((AddCircle.toCircle ((n * m) • x) : Circle) : ℂ)
  rw [smul_smul]

theorem fr_mul (n m : ℤ) (x : T16) :
    (fourier n x : ℂ) * fourier m x = fourier (n + m) x := by
  show ((AddCircle.toCircle (n • x) : Circle) : ℂ) * ((AddCircle.toCircle (m • x) : Circle) : ℂ) =
    ((AddCircle.toCircle ((n + m) • x) : Circle) : ℂ)
  rw [add_smul, AddCircle.toCircle_add, Circle.coe_mul]

theorem fr_norm (n : ℤ) (x : T16) : ‖(fourier n x : ℂ)‖ = 1 := Circle.norm_coe _

theorem fr_enorm (n : ℤ) (x : T16) : ‖(fourier n x : ℂ)‖ₑ = 1 := by
  rw [← ofReal_norm, fr_norm, ENNReal.ofReal_one]

theorem fr_cancel (n : ℤ) (x : T16) : (fourier (-n) x : ℂ) * fourier n x = 1 := by
  rw [fr_mul, neg_add_cancel]
  show ((AddCircle.toCircle ((0 : ℤ) • x) : Circle) : ℂ) = 1
  rw [zero_smul, AddCircle.toCircle_zero, Circle.coe_one]

theorem fr_measurable (n : ℤ) : Measurable fun x : T16 => (fourier n x : ℂ) :=
  (fourier n).continuous.measurable

variable [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16] [MeasurableConstSMul ℤ T16]

/-- Translation invariance on the right. -/
theorem trans_right (f : T16 → ℂ) (s : T16) : ∫ x, f (x + s) ∂hm = ∫ x, f x ∂hm := by
  have e : ∀ x, f (x + s) = f (s + x) := fun x => by rw [add_comm]
  simp only [e]
  exact integral_add_left_eq_self f s

/-- The constant input. -/
def one : T16 → ℂ := fun _ => 1

theorem one_meas : Measurable one := measurable_const

theorem one_le (y : T16) : ‖one y‖ₑ ≤ 1 := by
  show ‖(1 : ℂ)‖ₑ ≤ 1
  rw [enorm_one]

theorem one_L2 : eLpNorm one 2 hm < ⊤ :=
  (MemLp.of_bound one_meas.aestronglyMeasurable 1 (ae_of_all _ fun y => by
    show ‖(1 : ℂ)‖ ≤ 1
    rw [norm_one])).eLpNorm_lt_top

/-! ### The convolution -/

/-- `H(x) = ∫ G(x + m t) K(t) dt`. -/
def conv (G K : T16 → ℂ) (m : ℤ) (x : T16) : ℂ := ∫ t, G (x + m • t) * K t ∂hm

theorem conv_measurable {G K : T16 → ℂ} (hG : Measurable G) (hK : Measurable K) (m : ℤ) :
    Measurable (conv G K m) :=
  meas_param hm (F := fun x t => G (x + m • t) * K t)
    ((hG.comp (slot_measurable m)).mul (hK.comp measurable_snd))

theorem conv_L2 {G K : T16 → ℂ} (hG : Measurable G) (hG2 : eLpNorm G 2 hm < ⊤) {MK : ℝ≥0∞}
    (hMK : MK < ⊤) (hKb : ∀ t, ‖K t‖ₑ ≤ MK) (hK : Measurable K) (m : ℤ) :
    eLpNorm (conv G K m) 2 hm < ⊤ := by
  have hsm : Measurable fun z : T16 × T16 => Cube.sq2 G (z.1 + m • z.2) :=
    (Cube.sq2_measurable hG).comp (slot_measurable m)
  have hpt : ∀ x, ‖conv G K m x‖ₑ ^ (2 : ℝ) ≤
      MK ^ (2 : ℝ) * ∫⁻ t, Cube.sq2 G (x + m • t) ∂hm := by
    intro x
    have hGx : Measurable fun t : T16 => ‖G (x + m • t)‖ₑ :=
      (hG.comp (measurable_const.add (measurable_const_smul m))).enorm
    have h1 : ‖conv G K m x‖ₑ ≤ MK * (∫⁻ t, ‖G (x + m • t)‖ₑ ^ (2 : ℝ) ∂hm) ^ (1 / 2 : ℝ) := by
      calc ‖conv G K m x‖ₑ ≤ ∫⁻ t, ‖G (x + m • t) * K t‖ₑ ∂hm :=
            enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ t, MK * ‖G (x + m • t)‖ₑ ∂hm := by
            have h : ∀ t, ‖G (x + m • t) * K t‖ₑ ≤ MK * ‖G (x + m • t)‖ₑ := fun t => by
              rw [enorm_mul, mul_comm ‖G (x + m • t)‖ₑ]
              exact mul_le_mul' (hKb t) le_rfl
            exact lintegral_mono h
        _ = MK * ∫⁻ t, ‖G (x + m • t)‖ₑ ∂hm := lintegral_const_mul _ hGx
        _ ≤ _ := mul_le_mul' le_rfl (jensen2 hm hGx.aemeasurable)
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    rfl
  have hint : ∫⁻ x, ‖conv G K m x‖ₑ ^ (2 : ℝ) ∂hm ≤ MK ^ (2 : ℝ) * ∫⁻ y, Cube.sq2 G y ∂hm := by
    calc ∫⁻ x, ‖conv G K m x‖ₑ ^ (2 : ℝ) ∂hm
        ≤ ∫⁻ x, MK ^ (2 : ℝ) * ∫⁻ t, Cube.sq2 G (x + m • t) ∂hm ∂hm := lintegral_mono hpt
      _ = MK ^ (2 : ℝ) * ∫⁻ x, ∫⁻ t, Cube.sq2 G (x + m • t) ∂hm ∂hm :=
          lintegral_const_mul _ hsm.lintegral_prod_right'
      _ = MK ^ (2 : ℝ) * ∫⁻ z : T16 × T16, Cube.sq2 G (z.1 + m • z.2) ∂(hm.prod hm) := by
          rw [lintegral_prod _ hsm.aemeasurable]
      _ = _ := by
          rw [Telescope.lintegral_vertex hm hm (F := Cube.sq2 G) (Cube.sq2_measurable hG)
            (s := fun t => m • t) (measurable_const_smul m)]
  have hGfin : ∫⁻ y, Cube.sq2 G y ∂hm < ⊤ := by
    by_contra h
    have h1 := Cube.eLp2 hm hG
    rw [not_lt_top_iff.1 h, ENNReal.top_rpow_of_pos (by norm_num)] at h1
    rw [h1] at hG2
    exact lt_irrefl _ hG2
  rw [Cube.eLp2 hm (conv_measurable hG hK m)]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt (hint.trans_lt ?_))
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hMK.ne) hGfin

/-- **The convolution is diagonal in the Fourier basis.** -/
theorem conv_coeff {G K : T16 → ℂ} (hG : Measurable G) (hG2 : eLpNorm G 2 hm < ⊤)
    {MK : ℝ≥0∞} (hMK : MK < ⊤) (hKb : ∀ t, ‖K t‖ₑ ≤ MK) (hK : Measurable K) (m n : ℤ) :
    fourierCoeff (conv G K m) n = fourierCoeff G n * fourierCoeff K (-(n * m)) := by
  have hI : Integrable (Itg (fun z : T16 × T16 => (fourier (-n) z.1 : ℂ) * K z.2)
      one G one one 0 m 0 0) (hm.prod hm) :=
    Itg_integrable hm (((fr_measurable (-n)).comp measurable_fst).mul (hK.comp measurable_snd))
      one_meas hG one_meas one_meas (W := MK) (fun z => by
        rw [enorm_mul, fr_enorm, one_mul]
        exact hKb _) one_le one_le hMK ENNReal.one_lt_top ENNReal.one_lt_top one_L2 hG2 0 m 0 0
  have hI' : Integrable (Function.uncurry fun x t : T16 =>
      (fourier (-n) x : ℂ) * (G (x + m • t) * K t)) (hm.prod hm) := by
    refine hI.congr (ae_of_all _ fun z => ?_)
    simp only [Itg, one, Function.uncurry]
    ring
  have hinner : ∀ t : T16, ∫ x, (fourier (-n) x : ℂ) * (G (x + m • t) * K t) ∂hm =
      fourierCoeff G n * ((fourier (n * m) t : ℂ) * K t) := by
    intro t
    have e : ∀ x : T16, (fourier (-n) x : ℂ) * (G (x + m • t) * K t) =
        (fun y => (fourier (-n) y : ℂ) * G y) (x + m • t) * ((fourier (n * m) t : ℂ) * K t) := by
      intro x
      show _ = (fourier (-n) (x + m • t) : ℂ) * G (x + m • t) * ((fourier (n * m) t : ℂ) * K t)
      have h1 : (fourier (-n) (m • t) : ℂ) * fourier (n * m) t = 1 := by
        rw [← fr_smul]
        exact fr_cancel n (m • t)
      rw [fr_add]
      calc (fourier (-n) x : ℂ) * (G (x + m • t) * K t)
          = (fourier (-n) x : ℂ) * (G (x + m • t) * K t) *
              ((fourier (-n) (m • t) : ℂ) * fourier (n * m) t) := by rw [h1, mul_one]
        _ = _ := by ring
    simp only [e]
    rw [integral_mul_const, trans_right (fun y => (fourier (-n) y : ℂ) * G y) (m • t)]
    rfl
  calc fourierCoeff (conv G K m) n
      = ∫ x, ∫ t, (fourier (-n) x : ℂ) * (G (x + m • t) * K t) ∂hm ∂hm :=
        integral_congr_ae (ae_of_all _ fun x => (integral_const_mul _ _).symm)
    _ = ∫ t, ∫ x, (fourier (-n) x : ℂ) * (G (x + m • t) * K t) ∂hm ∂hm :=
        integral_integral_swap hI'
    _ = ∫ t, fourierCoeff G n * ((fourier (n * m) t : ℂ) * K t) ∂hm := by simp only [hinner]
    _ = fourierCoeff G n * ∫ t, (fourier (n * m) t : ℂ) * K t ∂hm := integral_const_mul _ _
    _ = _ := by
        congr 1
        show _ = ∫ t, (fourier (-(-(n * m))) t : ℂ) • K t ∂hm
        rw [neg_neg]
        rfl

/-- Parseval for a function in `L²`. -/
theorem parseval {h : T16 → ℂ} (hh : MemLp h 2 hm) :
    HasSum (fun n => ‖fourierCoeff h n‖ ^ 2) (∫ x, ‖h x‖ ^ 2 ∂hm) := by
  have h1 := hasSum_sq_fourierCoeff hh.toLp
  have hae := MemLp.coeFn_toLp hh
  rw [fourierCoeff_congr_ae hae] at h1
  have e : ∫ x, ‖(hh.toLp h : T16 → ℂ) x‖ ^ 2 ∂hm = ∫ x, ‖h x‖ ^ 2 ∂hm :=
    integral_congr_ae (hae.mono fun x hx => by
      show ‖(hh.toLp h : T16 → ℂ) x‖ ^ 2 = ‖h x‖ ^ 2
      rw [hx])
  rw [e] at h1
  exact h1

theorem L2_eq {h : T16 → ℂ} (hm' : Measurable h) (hh : MemLp h 2 hm) :
    eLpNorm h 2 hm = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂hm) ^ (1 / (2 : ℝ)) := by
  rw [Cube.eLp2 hm hm', ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).1 hh)
    (ae_of_all _ fun x => sq_nonneg _)]
  congr 1
  refine lintegral_congr fun x => ?_
  show ‖h x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖h x‖ ^ 2)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two]

/-- **Comparing coefficients compares `L²` norms.** -/
theorem l2_le {h g : T16 → ℂ} (mh : Measurable h) (mg : Measurable g) (hh : MemLp h 2 hm)
    (hg : MemLp g 2 hm) {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ n, ‖fourierCoeff h n‖ ≤ A * ‖fourierCoeff g n‖) :
    eLpNorm h 2 hm ≤ ENNReal.ofReal A * eLpNorm g 2 hm := by
  have h1 : ∫ x, ‖h x‖ ^ 2 ∂hm ≤ A ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂hm := by
    refine hasSum_le (fun n => ?_) (parseval hh) ((parseval hg).mul_left (A ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc n) 2
  rw [L2_eq mh hh, L2_eq mg hg]
  calc ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂hm) ^ (1 / (2 : ℝ))
      ≤ ENNReal.ofReal (A ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂hm) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) (by norm_num)
    _ = _ := by
        rw [ENNReal.ofReal_mul (sq_nonneg A),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg A) (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← Real.sqrt_eq_rpow, Real.sqrt_sq hA]

theorem memLp_of {h : T16 → ℂ} (h2 : eLpNorm h 2 hm < ⊤) : MemLp h 2 hm := memLp_iff.2 h2

/-- **The multiplier bound**: `|∫∫ K(t) F(x+jt) G(x+it)| ≤ sup|K̂| ‖F‖₂ ‖G‖₂`. -/
theorem conv_bound {F G K : T16 → ℂ} (hF : Measurable F) (hG : Measurable G) (hK : Measurable K)
    (hF2 : eLpNorm F 2 hm < ⊤) (hG2 : eLpNorm G 2 hm < ⊤) {MK : ℝ≥0∞} (hMK : MK < ⊤)
    (hKb : ∀ t, ‖K t‖ₑ ≤ MK) {A : ℝ} (hA : 0 ≤ A) (hAK : ∀ n, ‖fourierCoeff K n‖ ≤ A)
    (j i k ℓ : ℤ) :
    ‖Lam hm (fun z => K z.2) F G one one j i k ℓ‖ₑ ≤
      ENNReal.ofReal A * (eLpNorm F 2 hm * eLpNorm G 2 hm) := by
  have mK2 : Measurable fun z : T16 × T16 => K z.2 := hK.comp measurable_snd
  have hI : ∀ a b : ℤ, Integrable (Itg (fun z : T16 × T16 => K z.2) F G one one a b k ℓ)
      (hm.prod hm) := fun a b =>
    Itg_integrable hm mK2 hF hG one_meas one_meas (fun z => hKb z.2) one_le one_le hMK
      ENNReal.one_lt_top ENNReal.one_lt_top hF2 hG2 a b k ℓ
  -- move `F` to the base point
  have e1 : Lam hm (fun z => K z.2) F G one one j i k ℓ =
      Lam hm (fun z => K z.2) F G one one 0 (i - j) k ℓ := by
    unfold Lam
    rw [integral_prod_symm _ (hI j i), integral_prod_symm _ (hI 0 (i - j))]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show ∫ x, Itg (fun z : T16 × T16 => K z.2) F G one one j i k ℓ (x, t) ∂hm =
      ∫ x, Itg (fun z : T16 × T16 => K z.2) F G one one 0 (i - j) k ℓ (x, t) ∂hm
    rw [← trans_right (fun x => Itg (fun z : T16 × T16 => K z.2) F G one one 0 (i - j) k ℓ (x, t))
      (j • t)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have a1 : x + j • t + (0 : ℤ) • t = x + j • t := by rw [zero_smul, add_zero]
    have a2 : x + j • t + (i - j) • t = x + i • t := by rw [sub_smul]; abel
    simp only [Itg, one, a1, a2]
  have e2 : Lam hm (fun z => K z.2) F G one one 0 (i - j) k ℓ =
      ∫ x, F x * conv G K (i - j) x ∂hm := by
    unfold Lam
    rw [integral_prod _ (hI 0 (i - j))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ∫ t, Itg (fun z : T16 × T16 => K z.2) F G one one 0 (i - j) k ℓ (x, t) ∂hm =
      F x * ∫ t, G (x + (i - j) • t) * K t ∂hm
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have a1 : x + (0 : ℤ) • t = x := by rw [zero_smul, add_zero]
    simp only [Itg, one, a1]
    ring
  have mH := conv_measurable hG hK (i - j)
  have hH := conv_L2 hG hG2 hMK hKb hK (i - j)
  have hcmp : eLpNorm (conv G K (i - j)) 2 hm ≤ ENNReal.ofReal A * eLpNorm G 2 hm := by
    refine l2_le mH hG (memLp_of hH) (memLp_of hG2) hA fun n => ?_
    rw [conv_coeff hG hG2 hMK hKb hK, norm_mul, mul_comm ‖fourierCoeff G n‖]
    exact mul_le_mul_of_nonneg_right (hAK _) (norm_nonneg _)
  rw [e1, e2]
  have h := enorm_integral_mul_le hm hF mH
  have r1 : eLpNorm F 2 hm = (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂hm) ^ (1 / 2 : ℝ) := Cube.eLp2 hm hF
  have r2 : eLpNorm (conv G K (i - j)) 2 hm =
      (∫⁻ x, ‖conv G K (i - j) x‖ₑ ^ (2 : ℝ) ∂hm) ^ (1 / 2 : ℝ) := Cube.eLp2 hm mH
  rw [← r1, ← r2] at h
  calc _ ≤ eLpNorm F 2 hm * eLpNorm (conv G K (i - j)) 2 hm := h
    _ ≤ eLpNorm F 2 hm * (ENNReal.ofReal A * eLpNorm G 2 hm) := mul_le_mul' le_rfl hcmp
    _ = _ := by ring

/-! ### Kernel modes and the kernel series -/

/-- The kernel mode `e(m₁x) e(m₂t) K(t)`. -/
def modeK (K : T16 → ℂ) (m : ℤ × ℤ) (z : T16 × T16) : ℂ :=
  (fourier m.1 z.1 : ℂ) * fourier m.2 z.2 * K z.2

theorem modeK_measurable {K : T16 → ℂ} (hK : Measurable K) (m : ℤ × ℤ) :
    Measurable (modeK K m) :=
  (((fr_measurable m.1).comp measurable_fst).mul ((fr_measurable m.2).comp measurable_snd)).mul
    (hK.comp measurable_snd)

theorem modeK_enorm (K : T16 → ℂ) (m : ℤ × ℤ) (z : T16 × T16) : ‖modeK K m z‖ₑ = ‖K z.2‖ₑ := by
  unfold modeK
  rw [enorm_mul, enorm_mul, fr_enorm, fr_enorm, one_mul, one_mul]

/-- **One kernel mode.** -/
theorem mode_conv {F G K : T16 → ℂ} (hF : Measurable F) (hG : Measurable G) (hK : Measurable K)
    (hF2 : eLpNorm F 2 hm < ⊤) (hG2 : eLpNorm G 2 hm < ⊤) {MK : ℝ≥0∞} (hMK : MK < ⊤)
    (hKb : ∀ t, ‖K t‖ₑ ≤ MK) {A : ℝ} (hA : 0 ≤ A) (hAK : ∀ n, ‖fourierCoeff K n‖ ≤ A)
    (m : ℤ × ℤ) (j i k ℓ : ℤ) :
    ‖Lam hm (modeK K m) F G one one j i k ℓ‖ₑ ≤
      ENNReal.ofReal A * (eLpNorm F 2 hm * eLpNorm G 2 hm) := by
  set F' : T16 → ℂ := fun y => (fourier m.1 y : ℂ) * F y with hF'
  set s : ℤ := m.2 - m.1 * j with hs
  set K' : T16 → ℂ := fun t => (fourier s t : ℂ) * K t with hK'
  have mF' : Measurable F' := (fr_measurable m.1).mul hF
  have nF' : eLpNorm F' 2 hm = eLpNorm F 2 hm :=
    eLpNorm_char hm (fr_measurable m.1) (fr_norm m.1) hF
  have hK'b : ∀ t, ‖K' t‖ₑ ≤ MK := fun t => by
    simp only [hK']
    rw [enorm_mul, fr_enorm, one_mul]
    exact hKb t
  have hcoef : ∀ n, ‖fourierCoeff K' n‖ ≤ A := by
    intro n
    have e : fourierCoeff K' n = fourierCoeff K (n - s) := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      show (fourier (-n) t : ℂ) * ((fourier s t : ℂ) * K t) = (fourier (-(n - s)) t : ℂ) * K t
      rw [← mul_assoc, fr_mul, show -n + s = -(n - s) by ring]
    rw [e]
    exact hAK _
  have e : Lam hm (modeK K m) F G one one j i k ℓ =
      Lam hm (fun z => K' z.2) F' G one one j i k ℓ := by
    unfold Lam
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h1 : (fourier m.1 z.1 : ℂ) * fourier m.2 z.2 =
        fourier s z.2 * fourier m.1 (z.1 + j • z.2) := by
      rw [fr_add, fr_smul, hs, show m.2 - m.1 * j = m.2 + -(m.1 * j) by ring, ← fr_mul]
      calc (fourier m.1 z.1 : ℂ) * fourier m.2 z.2
          = (fourier m.1 z.1 : ℂ) * fourier m.2 z.2 *
              ((fourier (-(m.1 * j)) z.2 : ℂ) * fourier (m.1 * j) z.2) := by
            rw [fr_cancel, mul_one]
        _ = _ := by ring
    simp only [Itg, modeK, one, hF', hK']
    rw [h1]
    ring
  rw [e, ← nF']
  exact conv_bound mF' hG ((fr_measurable s).mul hK) (by rw [nF']; exact hF2) hG2 hMK hK'b hA
    hcoef j i k ℓ

/-- **The bilinear bound for an absolutely convergent kernel times `K(t)`.** -/
theorem multiplier_bound {F G K : T16 → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hK : Measurable K) (hF2 : eLpNorm F 2 hm < ⊤) (hG2 : eLpNorm G 2 hm < ⊤) {MK : ℝ≥0∞}
    (hMK : MK < ⊤) (hKb : ∀ t, ‖K t‖ₑ ≤ MK) {A : ℝ} (hA : 0 ≤ A)
    (hAK : ∀ n, ‖fourierCoeff K n‖ ≤ A) (a : ℤ × ℤ → ℂ) (ha : Summable fun m => ‖a m‖)
    {W : T16 × T16 → ℂ} (hser : ∀ p, W p = ∑' m, a m * modeK K m p) (j i k ℓ : ℤ) :
    ‖Lam hm W F G one one j i k ℓ‖ₑ ≤
      (∑' m, ‖a m‖ₑ) * (ENNReal.ofReal A * (eLpNorm F 2 hm * eLpNorm G 2 hm)) := by
  have hKm : ∀ m z, ‖modeK K m z‖ₑ ≤ MK := fun m z => by
    rw [modeK_enorm]
    exact hKb _
  have hI : ∀ m, Integrable (Itg (modeK K m) F G one one j i k ℓ) (hm.prod hm) := fun m =>
    Itg_integrable hm (modeK_measurable hK m) hF hG one_meas one_meas (hKm m) one_le one_le hMK
      ENNReal.one_lt_top ENNReal.one_lt_top hF2 hG2 j i k ℓ
  set Cr : ℝ≥0∞ := MK * 1 * 1 * (eLpNorm F 2 hm * eLpNorm G 2 hm) with hCr
  have hCrfin : Cr ≠ ⊤ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hMK ENNReal.one_lt_top) ENNReal.one_lt_top)
    (ENNReal.mul_lt_top hF2 hG2)).ne
  have hnorm : ∀ m, ∫ z, ‖Itg (modeK K m) F G one one j i k ℓ z‖ ∂(hm.prod hm) ≤ Cr.toReal := by
    intro m
    rw [integral_norm_eq_lintegral_enorm (hI m).aestronglyMeasurable]
    exact ENNReal.toReal_mono hCrfin (Itg_lint hm hF hG (hKm m) one_le one_le j i k ℓ)
  have hFint : ∀ m, Integrable (fun z => a m * Itg (modeK K m) F G one one j i k ℓ z)
      (hm.prod hm) := fun m => (hI m).const_mul (a m)
  have hsum : Summable fun m =>
      ∫ z, ‖a m * Itg (modeK K m) F G one one j i k ℓ z‖ ∂(hm.prod hm) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun z => norm_nonneg _) (fun m => ?_)
      (ha.mul_right Cr.toReal)
    simp only [norm_mul]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hnorm m) (norm_nonneg _)
  have hHS := hasSum_integral_of_summable_integral_norm hFint hsum
  have e : Lam hm W F G one one j i k ℓ =
      ∑' m, a m * Lam hm (modeK K m) F G one one j i k ℓ := by
    have e1 : ∀ m, ∫ z, a m * Itg (modeK K m) F G one one j i k ℓ z ∂(hm.prod hm) =
        a m * Lam hm (modeK K m) F G one one j i k ℓ := fun m => integral_const_mul _ _
    simp only [e1] at hHS
    rw [hHS.tsum_eq]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show Itg W F G one one j i k ℓ z = ∑' m, a m * Itg (modeK K m) F G one one j i k ℓ z
    simp only [Itg]
    rw [hser z, ← tsum_mul_right]
    exact tsum_congr fun m => mul_assoc _ _ _
  rw [e, ← ENNReal.tsum_mul_right]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun m => ?_)
  rw [enorm_mul]
  exact mul_le_mul' le_rfl (mode_conv hF hG hK hF2 hG2 hMK hKb hA hAK m j i k ℓ)

/-! ### Lemma 4.6 on an interval -/

/-- **Lemma 4.6, first assertion.**  `Q` is the bounded `t`-factor of a term of (4); `ζ` is the
fixed cutoff, equal to one for `|u| ≤ 1` and supported in `(-8, 8]`; `A` bounds
`A_r = sup_ξ |∫ Q(ru) ζ(u) e(-ξu) du|`.  The inputs in slots `σ 0, σ 1` are in `L²(I)` and vanish
off `I`; the other two slots carry the constant one. -/
theorem lemma_4_6_first {a r D : ℝ} (hr : 0 < r) {w : ℝ → ℝ → ℂ} (hw : Admissible a r D w)
    {Q ζ : ℝ → ℂ} (mQ : Measurable Q) (mζ : Measurable ζ) {MQ Mζ : ℝ} (hQ : ∀ t, ‖Q t‖ ≤ MQ)
    (hζ : ∀ u, ‖ζ u‖ ≤ Mζ) (hζ1 : ∀ u, |u| ≤ 1 → ζ u = 1) (hζ0 : ∀ u, u ∉ box → ζ u = 0)
    {A : ℝ} (hA : ∀ ξ : ℝ,
      ‖∫ u, Q (r * u) * ζ u * Complex.exp (-(2 * π * Complex.I * ξ * u))‖ ≤ A)
    (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ) (hz : ∀ j, Measurable (z j))
    (hF0 : ∀ x, x ∉ Ico a (a + r) → z (σ 0) x = 0)
    (hG0 : ∀ x, x ∉ Ico a (a + r) → z (σ 1) x = 0)
    (hF2 : eLpNorm (nrm a r (z (σ 0))) 2 (volume.restrict (Ico 0 1)) < ⊤)
    (hG2 : eLpNorm (nrm a r (z (σ 1))) 2 (volume.restrict (Ico 0 1)) < ⊤)
    (h1 : z (σ 2) = fun _ => 1) (h2 : z (σ 3) = fun _ => 1) :
    ‖LocalForm.HI r (fun x t => w x t * Q t) z‖ₑ ≤
      256 * (ENNReal.ofReal (Cq ^ 2 * D) * (ENNReal.ofReal (A / 16) *
        (eLpNorm (nrm a r (z (σ 0))) 2 (volume.restrict (Ico 0 1)) *
          eLpNorm (nrm a r (z (σ 1))) 2 (volume.restrict (Ico 0 1))))) := by
  obtain ⟨hG, b0, bx, bt, bxt, hsupp⟩ := hw.normalize hr
  set F : ℝ × ℝ → ℂ := fun p => w (a + r * p.1) (r * p.2) with hF
  obtain ⟨hs, htot⟩ := coeff_sum (A2_bound hG b0 bx bt bxt)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  -- the `t`-factor on the circle
  set K : T16 → ℂ := fun T => Q (r * rep T) * ζ (rep T) with hK
  have mK : Measurable K :=
    (mQ.comp (measurable_const.mul rep_measurable)).mul (mζ.comp rep_measurable)
  have hKb : ∀ t, ‖K t‖ₑ ≤ ENNReal.ofReal (MQ * Mζ) := fun t => by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hK]
    rw [norm_mul]
    exact mul_le_mul (hQ _) (hζ _) (norm_nonneg _) ((norm_nonneg _).trans (hQ 0))
  have hAK : ∀ n, ‖fourierCoeff K n‖ ≤ A / 16 := by
    intro n
    have hb : ∫ u, Q (r * u) * ζ u * Complex.exp (-(2 * π * Complex.I * ((n / 16 : ℝ) : ℂ) * u)) =
        16 * fourierCoeff K n := by
      refine integral_box (F := fun T => (fourier (-n) T : ℂ) • K T) (fun u hu => ?_)
        fun u hu => ?_
      · rw [hζ0 u hu, mul_zero, zero_mul]
      · show (fourier (-n) (u : T16) : ℂ) * (Q (r * rep (u : T16)) * ζ (rep (u : T16))) = _
        have hx : 2 * π * Complex.I * ((-n : ℤ) : ℂ) * u / ((16 : ℝ) : ℂ) =
            -(2 * π * Complex.I * ((n / 16 : ℝ) : ℂ) * u) := by
          push_cast
          ring
        rw [rep_coe hu, fourier_coe_apply, hx]
        ring
    have h16 := hA (n / 16)
    rw [hb, norm_mul, Complex.norm_ofNat] at h16
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    linarith
  -- the inputs on the circle
  have hout : ∀ {f : ℝ → ℂ}, (∀ x, x ∉ Ico a (a + r) → f x = 0) →
      ∀ y, y ∉ Ico (0 : ℝ) 1 → nrm a r f y = 0 := by
    intro f hf y hy
    refine hf _ fun hmem => hy ⟨?_, ?_⟩
    · by_contra hle
      have := mul_neg_of_pos_of_neg hr (not_le.1 hle)
      linarith [hmem.1]
    · by_contra hle
      have := mul_le_mul_of_nonneg_left (not_lt.1 hle) hr.le
      linarith [hmem.2]
  have hzm : ∀ j, Measurable (nrm a r (z j)) := fun j =>
    (hz j).comp (measurable_const.add (measurable_const.mul measurable_id))
  have mz : ∀ j, Measurable (Cube.ext16 (nrm a r (z j))) := fun j => ext16_measurable (hzm j)
  have hFc := Cube.eLpNorm_ext16_le _ (hzm (σ 0)) (mz _) (hout hF0)
  have hGc := Cube.eLpNorm_ext16_le _ (hzm (σ 1)) (mz _) (hout hG0)
  -- the kernel on the circle
  set W : T16 × T16 → ℂ := fun p => F (rep p.1, rep p.2) * K p.2 with hW
  have hser : ∀ p, W p = ∑' m : ℤ × ℤ, A2 F m.1 m.2 * modeK K m p := by
    intro p
    have h := kernel_series hG b0 bx bt bxt (rep_mem p.1) (rep_mem p.2)
    rw [coe_rep, coe_rep] at h
    show F (rep p.1, rep p.2) * K p.2 = _
    rw [h, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    unfold modeK
    ring
  have hWbox : ∀ x ∈ box, ∀ t ∈ box, W ((x : T16), (t : T16)) =
      w (a + r * x) (r * t) * Q (r * t) := by
    intro x hx t ht
    show F (rep (x : T16), rep (t : T16)) * (Q (r * rep (t : T16)) * ζ (rep (t : T16))) = _
    rw [rep_coe hx, rep_coe ht]
    show w (a + r * x) (r * t) * (Q (r * t) * ζ t) = _
    by_cases h0 : w (a + r * x) (r * t) = 0
    · rw [h0, zero_mul, zero_mul]
    · have s0 := hsupp x t h0 0
      have s1 := hsupp x t h0 1
      have a0 : x + (((0 : Fin 4) : ℕ) : ℝ) * t = x := by simp
      have a1 : x + (((1 : Fin 4) : ℕ) : ℝ) * t = x + t := by simp
      rw [a0] at s0
      rw [a1] at s1
      rw [hζ1 t (abs_le.2 ⟨by linarith [s0.2, s1.1], by linarith [s0.1, s1.2]⟩), mul_one]
  have hsupp' : ∀ x t, w (a + r * x) (r * t) * Q (r * t) ≠ 0 →
      ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo (0 : ℝ) 1 :=
    fun x t h => hsupp x t (left_ne_zero_of_mul h)
  have hmain := multiplier_bound (mz (σ 0)) (mz (σ 1)) mK (hFc.trans_lt hF2) (hGc.trans_lt hG2)
    ENNReal.ofReal_lt_top hKb (div_nonneg hA0 (by norm_num)) hAK (fun m => A2 F m.1 m.2) hs hser
    (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3)
  -- the kernel is bounded, so the double integral is an iterated one
  have mW : Measurable W :=
    (hG.smooth.continuous.measurable.comp ((rep_measurable.comp measurable_fst).prodMk
      (rep_measurable.comp measurable_snd))).mul (mK.comp measurable_snd)
  have hWb : ∀ p, ‖W p‖ₑ ≤ ENNReal.ofReal D * ENNReal.ofReal (MQ * Mζ) := fun p => by
    simp only [hW]
    rw [enorm_mul]
    refine mul_le_mul' ?_ (hKb _)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (b0 _)
  have hI := Itg_integrable hm mW (mz (σ 0)) (mz (σ 1)) one_meas one_meas hWb one_le one_le
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.one_lt_top
    ENNReal.one_lt_top (hFc.trans_lt hF2) (hGc.trans_lt hG2)
    (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3)
  have c2 : Cube.ext16 (nrm a r (z (σ 2))) = one := by
    rw [h1]
    rfl
  have c3 : Cube.ext16 (nrm a r (z (σ 3))) = one := by
    rw [h2]
    rfl
  have e : LocalForm.HI r (fun x t => w x t * Q t) z =
      256 * Lam hm W (Cube.ext16 (nrm a r (z (σ 0)))) (Cube.ext16 (nrm a r (z (σ 1)))) one one
        (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3) := by
    rw [HI_scale hr a (fun x t => w x t * Q t) z,
      HI_eq_circle (fun x t => w (a + r * x) (r * t) * Q (r * t)) (fun j => nrm a r (z j)) W
        hsupp' hWbox]
    congr 1
    unfold Lam
    rw [integral_prod _ hI]
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
    show W (x, t) * ∏ j : Fin 4, Cube.ext16 (nrm a r (z j)) (x + ((j : ℕ) : ℤ) • t) =
      W (x, t) * (Cube.ext16 (nrm a r (z (σ 0))) (x + slot σ 0 • t) *
        (Cube.ext16 (nrm a r (z (σ 1))) (x + slot σ 1 • t) * one (x + slot σ 2 • t) *
          one (x + slot σ 3 • t)))
    rw [← Equiv.prod_comp σ, Fin.prod_univ_four, c2, c3]
    unfold slot
    ring
  have h256 : ‖(256 : ℂ)‖ₑ = 256 := by
    rw [← ofReal_norm, Complex.norm_ofNat]
    norm_num
  rw [e, enorm_mul, h256]
  refine mul_le_mul' le_rfl (hmain.trans (mul_le_mul' htot (mul_le_mul' le_rfl ?_)))
  exact mul_le_mul' hFc hGc

end

end OpenAI086.Manuscript.VonNeumann

#print axioms OpenAI086.Manuscript.VonNeumann.lemma_4_6_first
