import OpenAI086.Manuscript.Lemma411Local

/-!
# Lemma 4.11: the Fourier series of the kernel (p. 27)

"Extend the kernel smoothly to a sufficiently large fixed periodic `(x,t)` box, supported where
its real arguments lie in `I`. … Its Fourier coefficient sum is bounded by a constant determined
by the fixed kernel bounds."

* `cf f n = (1/16) ∫_{-8}^{8} e(-nx/16) f(x) dx`, and `cf_two`: two integrations by parts give
  `cf f n = (2πin/16)⁻² cf f'' n` for `n ≠ 0`.
* `A2 F m n` — the double coefficient; `A2_bound`: `|A2 F m n| ≤ q(m) q(n) D` with
  `q(0) = 1`, `q(n) = 16/n²`, where `D` bounds `F, F_xx, F_tt, F_xxtt`.
* `kernel_series` — the double Fourier series converges absolutely to `F` on the box.
* `Admissible` — what is used of the admissible kernels of p. 4: `C⁴`, support where all
  `x + jt` lie inside `I`, and the bounds of condition (3) for `w, w_xx, w_tt, w_xxtt`.
* `lemma_4_11_first` — **Lemma 4.11, first bound**, on any interval `I = [a, a + r)`, with no
  assumption on Fourier series.
-/

namespace OpenAI086.Manuscript.VonNeumann

open MeasureTheory Set
open scoped ENNReal ComplexConjugate Real

noncomputable section

/-! ### One-dimensional coefficients -/

/-- `e(-nx/16)`. -/
def E (n : ℤ) (x : ℝ) : ℂ := fourier (-n) (x : AddCircle (16 : ℝ))

/-- `2πin/16`. -/
def om (n : ℤ) : ℂ := ((2 * π * n / 16 : ℝ) : ℂ) * Complex.I

theorem E_norm (n : ℤ) (x : ℝ) : ‖E n x‖ = 1 := Circle.norm_coe _

theorem E_deriv (n : ℤ) (x : ℝ) : HasDerivAt (E n) (-(om n) * E n x) x := by
  have h := hasDerivAt_fourier_neg (16 : ℝ) n x
  refine h.congr_deriv ?_
  show -2 * π * Complex.I * n / ((16 : ℝ) : ℂ) * E n x = -(om n) * E n x
  unfold om
  push_cast
  ring

theorem E_continuous (n : ℤ) : Continuous (E n) :=
  continuous_iff_continuousAt.2 fun x => (E_deriv n x).continuousAt

/-- The Fourier coefficient on `(-8, 8]`. -/
def cf (f : ℝ → ℂ) (n : ℤ) : ℂ := (1 / 16 : ℂ) * ∫ x in (-8 : ℝ)..8, E n x * f x

theorem cf_const_mul (c : ℂ) (f : ℝ → ℂ) (n : ℤ) : cf (fun x => c * f x) n = c * cf f n := by
  unfold cf
  have e : ∀ x, E n x * (c * f x) = c * (E n x * f x) := fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem cf_bound {f : ℝ → ℂ} {D : ℝ} (h : ∀ x, ‖f x‖ ≤ D) (n : ℤ) : ‖cf f n‖ ≤ D := by
  have h1 : ‖∫ x in (-8 : ℝ)..8, E n x * f x‖ ≤ D * |(8 : ℝ) - (-8)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => by
      rw [norm_mul, E_norm, one_mul]
      exact h x
  have h2 : |(8 : ℝ) - (-8)| = 16 := by norm_num
  have h3 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  unfold cf
  rw [norm_mul, h3]
  rw [h2] at h1
  linarith

/-- One integration by parts. -/
theorem cf_deriv {f f' : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (h1 : f 8 = 0) (h2 : f (-8) = 0) (n : ℤ) : cf f' n = om n * cf f n := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hder : ∀ x, HasDerivAt (fun y => E n y * f y)
      (-(om n) * (E n x * f x) + E n x * f' x) x := fun x =>
    ((E_deriv n x).mul (hd x)).congr_deriv (by ring)
  have c1 : Continuous fun x => -(om n) * (E n x * f x) :=
    continuous_const.mul ((E_continuous n).mul hf)
  have c2 : Continuous fun x => E n x * f' x := (E_continuous n).mul hf'
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc (-8 : ℝ) 8) => hder x) ((c1.add c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, h1, h2, mul_zero, mul_zero, sub_zero] at h0
  unfold cf
  linear_combination (1 / 16 : ℂ) * h0

theorem om_norm (n : ℤ) : ‖om n‖ = 2 * π * |(n : ℝ)| / 16 := by
  unfold om
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos (by norm_num : (0 : ℝ) < 16)]

theorem om_ne {n : ℤ} (hn : n ≠ 0) : om n ≠ 0 := by
  have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  rw [← norm_pos_iff, om_norm]
  positivity

/-- Two integrations by parts. -/
theorem cf_two {f f' f'' : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) (hc : Continuous f'') (h1 : f 8 = 0) (h2 : f (-8) = 0)
    (h1' : f' 8 = 0) (h2' : f' (-8) = 0) {n : ℤ} (hn : n ≠ 0) :
    cf f n = (om n ^ 2)⁻¹ * cf f'' n := by
  have hf' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hd' x).continuousAt
  have h0 : om n ^ 2 ≠ 0 := pow_ne_zero 2 (om_ne hn)
  rw [cf_deriv hd' hc h1' h2' n, cf_deriv hd hf' h1 h2 n, eq_inv_mul_iff_mul_eq₀ h0]
  ring

/-- The decay weight. -/
def q (n : ℤ) : ℝ := if n = 0 then 1 else 16 / (n : ℝ) ^ 2

theorem q_nonneg (n : ℤ) : 0 ≤ q n := by
  unfold q
  split_ifs
  · exact zero_le_one
  · positivity

theorem om_inv_le {n : ℤ} (hn : n ≠ 0) : ‖(om n ^ 2)⁻¹‖ ≤ q n := by
  have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  have h1 : |(n : ℝ)| / 4 ≤ ‖om n‖ := by
    rw [om_norm]
    have hπ := Real.pi_gt_three
    nlinarith [mul_pos (sub_pos.2 hπ) hn']
  have h2 : (|(n : ℝ)| / 4) ^ 2 ≤ ‖om n‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have e : (|(n : ℝ)| / 4) ^ 2 = (n : ℝ) ^ 2 / 16 := by
    rw [div_pow, sq_abs]
    norm_num
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 / 16 := by
    rw [← e]
    positivity
  rw [norm_inv, norm_pow]
  unfold q
  rw [if_neg hn]
  calc (‖om n‖ ^ 2)⁻¹ ≤ ((n : ℝ) ^ 2 / 16)⁻¹ := inv_anti₀ hpos (by rw [← e]; exact h2)
    _ = 16 / (n : ℝ) ^ 2 := inv_div _ _

theorem q_summable : Summable q := by
  have h1 : Summable fun n : ℤ => if n = 0 then (1 : ℝ) else 0 := 
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  have h2 : Summable fun n : ℤ => 16 * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.2 one_lt_two).mul_left 16
  refine Summable.of_nonneg_of_le q_nonneg (fun n => ?_) (h1.add h2)
  show q n ≤ (if n = 0 then (1 : ℝ) else 0) + 16 * (1 / (n : ℝ) ^ 2)
  unfold q
  split_ifs with h
  · have : (0 : ℝ) ≤ 16 * (1 / (n : ℝ) ^ 2) := by positivity
    linarith
  · rw [zero_add, mul_one_div]

/-- The absolute constant `∑ q(n)`. -/
def Cq : ℝ := ∑' n, q n

variable [Fact ((0 : ℝ) < 16)]

theorem fourierCoeff_lift (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeff (AddCircle.liftIoc (16 : ℝ) (-8) f) n = cf f n := by
  have h : ∫ x in (-8 : ℝ)..(-8 + 16), fourier (-n) (x : AddCircle (16 : ℝ)) •
      AddCircle.liftIoc (16 : ℝ) (-8) f (x : AddCircle (16 : ℝ)) =
      ∫ x in (-8 : ℝ)..8, E n x * f x := by
    have e8 : (-8 : ℝ) + 16 = 8 := by norm_num
    calc _ = ∫ x in (-8 : ℝ)..(-8 + 16), E n x * f x := by
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
          rw [uIoc_of_le (by norm_num)] at hx
          rw [AddCircle.liftIoc_coe_apply hx, smul_eq_mul]
          rfl
      _ = _ := by rw [e8]
  rw [fourierCoeff_eq_intervalIntegral _ n (-8), h, Complex.real_smul]
  unfold cf
  congr 1
  norm_num

/-- **Pointwise Fourier inversion on the box.** -/
theorem hasSum_box {f : ℝ → ℂ} (hf : Continuous f) (h1 : f 8 = 0) (h2 : f (-8) = 0)
    (hs : Summable (cf f)) {x : ℝ} (hx : x ∈ box) :
    HasSum (fun n => cf f n * fourier n (x : AddCircle (16 : ℝ))) (f x) := by
  have hends : f (-8) = f (-8 + 16) := by
    rw [show (-8 : ℝ) + 16 = 8 by norm_num, h1, h2]
  let g : C(AddCircle (16 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc (16 : ℝ) (-8) f, AddCircle.liftIoc_continuous hends hf.continuousOn⟩
  have hc : fourierCoeff g = cf f := funext fun n => fourierCoeff_lift f n
  have hsum : Summable (fourierCoeff g) := by rw [hc]; exact hs
  have h := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle (16 : ℝ))
  have hgx : g (x : AddCircle (16 : ℝ)) = f x := AddCircle.liftIoc_coe_apply hx
  rw [hgx, hc] at h
  simpa only [smul_eq_mul] using h

/-! ### Compactly supported functions of `(x, t)` and their directional derivatives -/

omit [Fact ((0 : ℝ) < 16)]

/-- The directional derivative `∂_v F`. -/
def dir (v : ℝ × ℝ) (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ F p v

def Dxx (F : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := dir (1, 0) (dir (1, 0) F)

def Dtt (F : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := dir (0, 1) (dir (0, 1) F)

/-- `C^k` with support in `[-1,1]²`. -/
structure Good (k : ℕ) (F : ℝ × ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ k F
  supp : tsupport F ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

namespace Good

variable {k : ℕ} {F : ℝ × ℝ → ℂ}

theorem dir (h : Good (k + 1) F) (v : ℝ × ℝ) : Good k (VonNeumann.dir v F) where
  smooth := by
    have h1 : ContDiff ℝ k (fderiv ℝ F) := h.smooth.fderiv_right (by exact_mod_cast le_rfl)
    exact h1.clm_apply contDiff_const
  supp := by
    refine (closure_minimal ?_ (isClosed_tsupport F)).trans h.supp
    intro p hp
    refine support_fderiv_subset ℝ (Function.mem_support.2 fun h0 => ?_)
    apply Function.mem_support.1 hp
    show fderiv ℝ F p v = 0
    rw [h0]
    rfl

theorem of_le {l : ℕ} (h : Good k F) (hl : l ≤ k) : Good l F :=
  ⟨h.smooth.of_le (by exact_mod_cast hl), h.supp⟩

theorem zero (h : Good k F) {p : ℝ × ℝ} (hp : p ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    F p = 0 := by
  by_contra h0
  exact hp (h.supp (subset_tsupport F (Function.mem_support.2 h0)))

theorem x8 (h : Good k F) (t : ℝ) : F (8, t) = 0 :=
  h.zero fun hp => by linarith [hp.1.2]

theorem x8' (h : Good k F) (t : ℝ) : F (-8, t) = 0 :=
  h.zero fun hp => by linarith [hp.1.1]

theorem t8 (h : Good k F) (x : ℝ) : F (x, 8) = 0 :=
  h.zero fun hp => by linarith [hp.2.2]

theorem t8' (h : Good k F) (x : ℝ) : F (x, -8) = 0 :=
  h.zero fun hp => by linarith [hp.2.1]

theorem differentiable (h : Good (k + 1) F) : Differentiable ℝ F :=
  h.smooth.differentiable (by exact_mod_cast Nat.succ_ne_zero k)

end Good

theorem deriv_x {F : ℝ × ℝ → ℂ} (hF : Differentiable ℝ F) (x t : ℝ) :
    HasDerivAt (fun y => F (y, t)) (dir (1, 0) F (x, t)) x :=
  HasFDerivAt.comp_hasDerivAt x (f := fun y : ℝ => (y, t)) (hF (x, t)).hasFDerivAt
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))

theorem deriv_t {F : ℝ × ℝ → ℂ} (hF : Differentiable ℝ F) (x t : ℝ) :
    HasDerivAt (fun y => F (x, y)) (dir (0, 1) F (x, t)) t :=
  HasFDerivAt.comp_hasDerivAt t (f := fun y : ℝ => (x, y)) (hF (x, t)).hasFDerivAt
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

theorem slice_x {F : ℝ × ℝ → ℂ} (hF : Continuous F) (t : ℝ) : Continuous fun x => F (x, t) :=
  hF.comp (continuous_id.prodMk continuous_const)

theorem slice_t {F : ℝ × ℝ → ℂ} (hF : Continuous F) (x : ℝ) : Continuous fun t => F (x, t) :=
  hF.comp (continuous_const.prodMk continuous_id)

theorem cf_x {F : ℝ × ℝ → ℂ} (hF : Good 2 F) (t : ℝ) {m : ℤ} (hm : m ≠ 0) :
    cf (fun x => F (x, t)) m = (om m ^ 2)⁻¹ * cf (fun x => Dxx F (x, t)) m :=
  cf_two (deriv_x hF.differentiable · t) (deriv_x (hF.dir (1, 0)).differentiable · t)
    (slice_x ((hF.dir (1, 0)).dir (k := 0) (1, 0)).smooth.continuous t) (hF.x8 t) (hF.x8' t)
    ((hF.dir (1, 0)).x8 t) ((hF.dir (1, 0)).x8' t) hm

theorem cf_t {F : ℝ × ℝ → ℂ} (hF : Good 2 F) (x : ℝ) {n : ℤ} (hn : n ≠ 0) :
    cf (fun t => F (x, t)) n = (om n ^ 2)⁻¹ * cf (fun t => Dtt F (x, t)) n :=
  cf_two (deriv_t hF.differentiable x) (deriv_t (hF.dir (0, 1)).differentiable x)
    (slice_t ((hF.dir (0, 1)).dir (k := 0) (0, 1)).smooth.continuous x) (hF.t8 x) (hF.t8' x)
    ((hF.dir (0, 1)).t8 x) ((hF.dir (0, 1)).t8' x) hn

/-! ### The double coefficients -/

/-- The double Fourier coefficient. -/
def A2 (F : ℝ × ℝ → ℂ) (m n : ℤ) : ℂ := cf (fun t => cf (fun x => F (x, t)) m) n

/-- Fubini for the double coefficient. -/
theorem A2_swap {F : ℝ × ℝ → ℂ} (hF : Continuous F) (m n : ℤ) :
    A2 F m n = cf (fun x => cf (fun t => F (x, t)) n) m := by
  have hc : Continuous fun p : ℝ × ℝ => E n p.1 * (E m p.2 * F (p.2, p.1)) :=
    ((E_continuous n).comp continuous_fst).mul (((E_continuous m).comp continuous_snd).mul
      (hF.comp (continuous_snd.prodMk continuous_fst)))
  have hsub : uIoc (-8 : ℝ) 8 ×ˢ uIoc (-8 : ℝ) 8 ⊆ Icc (-8 : ℝ) 8 ×ˢ Icc (-8 : ℝ) 8 := by
    rw [uIoc_of_le (by norm_num)]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hint : IntegrableOn (Function.uncurry fun t x : ℝ => E n t * (E m x * F (x, t)))
      (uIoc (-8 : ℝ) 8 ×ˢ uIoc (-8 : ℝ) 8) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hswap := intervalIntegral_intervalIntegral_swap hint
  have e1 : ∀ t : ℝ, E n t * cf (fun x => F (x, t)) m =
      (1 / 16 : ℂ) * ∫ x in (-8 : ℝ)..8, E n t * (E m x * F (x, t)) := fun t => by
    unfold cf
    rw [intervalIntegral.integral_const_mul]
    ring
  have e2 : ∀ x : ℝ, E m x * cf (fun t => F (x, t)) n =
      (1 / 16 : ℂ) * ∫ t in (-8 : ℝ)..8, E n t * (E m x * F (x, t)) := fun x => by
    have e3 : ∀ t : ℝ, E n t * (E m x * F (x, t)) = E m x * (E n t * F (x, t)) :=
      fun t => by ring
    simp only [e3]
    unfold cf
    rw [intervalIntegral.integral_const_mul]
    ring
  show (1 / 16 : ℂ) * ∫ t in (-8 : ℝ)..8, E n t * cf (fun x => F (x, t)) m =
    (1 / 16 : ℂ) * ∫ x in (-8 : ℝ)..8, E m x * cf (fun t => F (x, t)) n
  simp only [e1, e2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hswap]

theorem A2_x {F : ℝ × ℝ → ℂ} (hF : Good 2 F) {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    A2 F m n = (om m ^ 2)⁻¹ * A2 (Dxx F) m n := by
  unfold A2
  rw [← cf_const_mul]
  congr 1
  funext t
  exact cf_x hF t hm

theorem A2_t {F : ℝ × ℝ → ℂ} (hF : Good 2 F) (m : ℤ) {n : ℤ} (hn : n ≠ 0) :
    A2 F m n = (om n ^ 2)⁻¹ * A2 (Dtt F) m n := by
  rw [A2_swap hF.smooth.continuous,
    A2_swap ((hF.dir (0, 1)).dir (k := 0) (0, 1)).smooth.continuous, ← cf_const_mul]
  congr 1
  funext x
  exact cf_t hF x hn

theorem A2_triv {F : ℝ × ℝ → ℂ} {D : ℝ} (h : ∀ p, ‖F p‖ ≤ D) (m n : ℤ) : ‖A2 F m n‖ ≤ D :=
  cf_bound (fun t => cf_bound (fun x => h (x, t)) m) n

/-- **Decay of the double coefficients.** -/
theorem A2_bound {F : ℝ × ℝ → ℂ} (hF : Good 4 F) {D : ℝ} (h0 : ∀ p, ‖F p‖ ≤ D)
    (hx : ∀ p, ‖Dxx F p‖ ≤ D) (ht : ∀ p, ‖Dtt F p‖ ≤ D) (hxt : ∀ p, ‖Dtt (Dxx F) p‖ ≤ D)
    (m n : ℤ) : ‖A2 F m n‖ ≤ q m * (q n * D) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (h0 0)
  have hF2 : Good 2 F := hF.of_le (by norm_num)
  have hX2 : Good 2 (Dxx F) := (hF.dir (k := 3) (1, 0)).dir (1, 0)
  have hq0 : q 0 = 1 := if_pos rfl
  -- the `t` variable, for any function with both bounds
  have step : ∀ {H : ℝ × ℝ → ℂ}, Good 2 H → (∀ p, ‖H p‖ ≤ D) → (∀ p, ‖Dtt H p‖ ≤ D) →
      ‖A2 H m n‖ ≤ q n * D := by
    intro H hH b1 b2
    by_cases hn : n = 0
    · rw [hn, hq0, one_mul]
      exact A2_triv b1 m 0
    · rw [A2_t hH m hn, norm_mul]
      exact mul_le_mul (om_inv_le hn) (A2_triv b2 m n) (norm_nonneg _) (q_nonneg n)
  by_cases hm : m = 0
  · have h := step hF2 h0 ht
    rw [hm] at h ⊢
    rw [hq0, one_mul]
    exact h
  · rw [A2_x hF2 hm n, norm_mul]
    exact mul_le_mul (om_inv_le hm) (step hX2 hx hxt) (norm_nonneg _) (q_nonneg m)

theorem weight_summable (D : ℝ) : Summable fun m : ℤ × ℤ => q m.1 * (q m.2 * D) := by
  have h := (q_summable.mul_of_nonneg q_summable q_nonneg q_nonneg).mul_right D
  exact h.congr fun m => mul_assoc _ _ _

variable [Fact ((0 : ℝ) < 16)]

/-- **The double Fourier series converges to `F` on the box.** -/
theorem kernel_series {F : ℝ × ℝ → ℂ} (hF : Good 4 F) {D : ℝ} (h0 : ∀ p, ‖F p‖ ≤ D)
    (hx : ∀ p, ‖Dxx F p‖ ≤ D) (ht : ∀ p, ‖Dtt F p‖ ≤ D) (hxt : ∀ p, ‖Dtt (Dxx F) p‖ ≤ D)
    {x t : ℝ} (hxb : x ∈ box) (htb : t ∈ box) :
    F (x, t) = ∑' m : ℤ × ℤ, A2 F m.1 m.2 *
      (fourier m.1 (x : AddCircle (16 : ℝ)) * fourier m.2 (t : AddCircle (16 : ℝ))) := by
  have hF2 : Good 2 F := hF.of_le (by norm_num)
  have hFc : Continuous F := hF.smooth.continuous
  have hb := A2_bound hF h0 hx ht hxt
  -- the coefficient in `x`, as a function of `t`
  have hBbd : ∀ (m : ℤ) (s : ℝ), ‖cf (fun y => F (y, s)) m‖ ≤ q m * D := by
    intro m s
    by_cases hm : m = 0
    · rw [hm, show q 0 = 1 from if_pos rfl, one_mul]
      exact cf_bound (fun y => h0 (y, s)) 0
    · rw [cf_x hF2 s hm, norm_mul]
      exact mul_le_mul (om_inv_le hm) (cf_bound (fun y => hx (y, s)) m) (norm_nonneg _)
        (q_nonneg m)
  have hBc : ∀ m : ℤ, Continuous fun s => cf (fun y => F (y, s)) m := by
    intro m
    have hcont : Continuous (Function.uncurry fun s y : ℝ => E m y * F (y, s)) :=
      ((E_continuous m).comp continuous_snd).mul
        (hFc.comp (continuous_snd.prodMk continuous_fst))
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont (-8) 8)
  have hB0 : ∀ (m : ℤ) (s : ℝ), (∀ y, F (y, s) = 0) → cf (fun y => F (y, s)) m = 0 := by
    intro m s h
    simp only [h, cf, mul_zero, intervalIntegral.integral_zero]
  -- inner series, in `t`
  have hin : ∀ m : ℤ, HasSum (fun n => A2 F m n * fourier n (t : AddCircle (16 : ℝ)))
      (cf (fun y => F (y, t)) m) := by
    intro m
    refine hasSum_box (hBc m) (hB0 m 8 hF.t8) (hB0 m (-8) hF.t8') ?_ htb
    refine Summable.of_norm_bounded (g := fun n => q m * (q n * D))
      ((q_summable.mul_right D).mul_left (q m)) fun n => hb m n
  -- outer series, in `x`
  have hout : HasSum (fun m => cf (fun y => F (y, t)) m * fourier m (x : AddCircle (16 : ℝ)))
      (F (x, t)) := by
    refine hasSum_box (slice_x hFc t) (hF.x8 t) (hF.x8' t) ?_ hxb
    exact Summable.of_norm_bounded (g := fun m => q m * D) (q_summable.mul_right D)
      fun m => hBbd m t
  have hall : Summable fun m : ℤ × ℤ => A2 F m.1 m.2 *
      (fourier m.1 (x : AddCircle (16 : ℝ)) * fourier m.2 (t : AddCircle (16 : ℝ))) := by
    refine Summable.of_norm_bounded (g := fun m : ℤ × ℤ => q m.1 * (q m.2 * D))
      (weight_summable D) fun m => ?_
    have e1 : ‖(fourier m.1 (x : AddCircle (16 : ℝ)) : ℂ)‖ = 1 := Circle.norm_coe _
    have e2 : ‖(fourier m.2 (t : AddCircle (16 : ℝ)) : ℂ)‖ = 1 := Circle.norm_coe _
    rw [norm_mul, norm_mul, e1, e2, one_mul, mul_one]
    exact hb m.1 m.2
  have hrow : ∀ m : ℤ, HasSum (fun n => A2 F m n *
      (fourier m (x : AddCircle (16 : ℝ)) * fourier n (t : AddCircle (16 : ℝ))))
      (cf (fun y => F (y, t)) m * fourier m (x : AddCircle (16 : ℝ))) := by
    intro m
    have h := (hin m).mul_right (fourier m (x : AddCircle (16 : ℝ)))
    have e : (fun n => A2 F m n *
        (fourier m (x : AddCircle (16 : ℝ)) * fourier n (t : AddCircle (16 : ℝ)))) =
        fun n => A2 F m n * fourier n (t : AddCircle (16 : ℝ)) *
          fourier m (x : AddCircle (16 : ℝ)) := funext fun n => by ring
    rw [e]
    exact h
  exact ((hall.hasSum.prod_fiberwise hrow).unique hout).symm

/-! ### The kernel on the circle -/

/-- The representative of a point of `T₁₆` in `(-8, 8]`. -/
def rep (X : AddCircle (16 : ℝ)) : ℝ :=
  ((AddCircle.measurableEquivIoc (16 : ℝ) (-8) X : Ioc (-8 : ℝ) (-8 + 16)) : ℝ)

theorem rep_measurable : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16 : ℝ) (-8)).measurable

theorem rep_mem (X : AddCircle (16 : ℝ)) : rep X ∈ box :=
  (AddCircle.measurableEquivIoc (16 : ℝ) (-8) X).2

theorem rep_coe {x : ℝ} (hx : x ∈ box) : rep (x : AddCircle (16 : ℝ)) = x :=
  congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (16 : ℝ)) (a := -8) hx)

theorem coe_rep (X : AddCircle (16 : ℝ)) : ((rep X : ℝ) : AddCircle (16 : ℝ)) = X :=
  (AddCircle.equivIoc (16 : ℝ) (-8)).symm_apply_apply X

theorem coeff_sum {F : ℝ × ℝ → ℂ} {D : ℝ}
    (hb : ∀ m n, ‖A2 F m n‖ ≤ q m * (q n * D)) :
    (Summable fun m : ℤ × ℤ => ‖A2 F m.1 m.2‖) ∧
      ∑' m : ℤ × ℤ, ‖A2 F m.1 m.2‖ₑ ≤ ENNReal.ofReal (Cq ^ 2 * D) := by
  have hs : Summable fun m : ℤ × ℤ => ‖A2 F m.1 m.2‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hb m.1 m.2) (weight_summable D)
  refine ⟨hs, ?_⟩
  have e : ∑' m : ℤ × ℤ, ‖A2 F m.1 m.2‖ₑ = ENNReal.ofReal (∑' m : ℤ × ℤ, ‖A2 F m.1 m.2‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => norm_nonneg _) hs]
    exact tsum_congr fun m => (ofReal_norm _).symm
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  have hqq : HasSum (fun m : ℤ × ℤ => q m.1 * (q m.2 * D)) (Cq * (Cq * D)) := by
    refine HasSum.mul (q_summable.hasSum) (q_summable.hasSum.mul_right D) ?_
    exact weight_summable D
  calc ∑' m : ℤ × ℤ, ‖A2 F m.1 m.2‖ ≤ ∑' m : ℤ × ℤ, q m.1 * (q m.2 * D) :=
        hs.tsum_le_tsum (fun m => hb m.1 m.2) (weight_summable D)
    _ = Cq * (Cq * D) := hqq.tsum_eq
    _ = Cq ^ 2 * D := by ring

/-! ### Admissible kernels -/

omit [Fact ((0 : ℝ) < 16)]

/-- The properties of an admissible kernel on `I = [a, a + r)` used for Lemma 4.11 (p. 4,
conditions (1) and (3)). -/
structure Admissible (a r D : ℝ) (w : ℝ → ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 4 fun p : ℝ × ℝ => w p.1 p.2
  supp : ∀ x t, w x t ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo a (a + r)
  b0 : ∀ p : ℝ × ℝ, ‖w p.1 p.2‖ ≤ D
  bx : ∀ p, r ^ 2 * ‖Dxx (fun p : ℝ × ℝ => w p.1 p.2) p‖ ≤ D
  bt : ∀ p, r ^ 2 * ‖Dtt (fun p : ℝ × ℝ => w p.1 p.2) p‖ ≤ D
  bxt : ∀ p, r ^ 4 * ‖Dtt (Dxx fun p : ℝ × ℝ => w p.1 p.2) p‖ ≤ D

/-- `(x, t) ↦ (a + r x, r t)`. -/
def aff (a r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (a + r * p.1, r * p.2)

theorem aff_contDiff (a r : ℝ) (k : ℕ) : ContDiff ℝ k (aff a r) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    (contDiff_const.mul contDiff_snd)

theorem dir_smul_vec (H : ℝ × ℝ → ℂ) (p v : ℝ × ℝ) (r : ℝ) :
    dir (r • v) H p = (r : ℂ) * dir v H p := by
  unfold dir
  rw [map_smul, Complex.real_smul]

theorem dir_x_aff {H : ℝ × ℝ → ℂ} (hH : Differentiable ℝ H) (a r : ℝ) (c : ℂ) :
    dir (1, 0) (fun p => c * H (aff a r p)) = fun p => (c * r) * dir (1, 0) H (aff a r p) := by
  funext p
  have hφ : Differentiable ℝ (aff a r) := (aff_contDiff a r 1).differentiable (by norm_num)
  have h1 := deriv_x (F := fun p => c * H (aff a r p)) ((hH.comp hφ).const_mul c) p.1 p.2
  have hcurve : HasDerivAt (fun y : ℝ => aff a r (y, p.2)) (r • ((1 : ℝ), (0 : ℝ))) p.1 := by
    have h : HasDerivAt (fun y : ℝ => a + r * y) (r * 1) p.1 :=
      ((hasDerivAt_id' p.1).const_mul r).const_add a
    refine (h.prodMk (hasDerivAt_const p.1 (r * p.2))).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun y : ℝ => c * H (aff a r (y, p.2)))
      (c * dir (r • ((1 : ℝ), (0 : ℝ))) H (aff a r p)) p.1 :=
    (HasFDerivAt.comp_hasDerivAt p.1 (hH (aff a r p)).hasFDerivAt hcurve).const_mul c
  have h := h1.unique h2
  rw [dir_smul_vec, ← mul_assoc] at h
  exact h

theorem dir_t_aff {H : ℝ × ℝ → ℂ} (hH : Differentiable ℝ H) (a r : ℝ) (c : ℂ) :
    dir (0, 1) (fun p => c * H (aff a r p)) = fun p => (c * r) * dir (0, 1) H (aff a r p) := by
  funext p
  have hφ : Differentiable ℝ (aff a r) := (aff_contDiff a r 1).differentiable (by norm_num)
  have h1 := deriv_t (F := fun p => c * H (aff a r p)) ((hH.comp hφ).const_mul c) p.1 p.2
  have hcurve : HasDerivAt (fun y : ℝ => aff a r (p.1, y)) (r • ((0 : ℝ), (1 : ℝ))) p.2 := by
    have h : HasDerivAt (fun y : ℝ => r * y) (r * 1) p.2 := (hasDerivAt_id' p.2).const_mul r
    refine ((hasDerivAt_const p.2 (a + r * p.1)).prodMk h).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun y : ℝ => c * H (aff a r (p.1, y)))
      (c * dir (r • ((0 : ℝ), (1 : ℝ))) H (aff a r p)) p.2 :=
    (HasFDerivAt.comp_hasDerivAt p.2 (hH (aff a r p)).hasFDerivAt hcurve).const_mul c
  have h := h1.unique h2
  rw [dir_smul_vec, ← mul_assoc] at h
  exact h

theorem dir_smooth {H : ℝ × ℝ → ℂ} {k : ℕ} (hH : ContDiff ℝ (k + 1 : ℕ) H) (v : ℝ × ℝ) :
    ContDiff ℝ k (dir v H) :=
  (hH.fderiv_right (m := k) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

theorem Dxx_aff {H : ℝ × ℝ → ℂ} (hH : ContDiff ℝ (2 : ℕ) H) (a r : ℝ) (c : ℂ) :
    Dxx (fun p => c * H (aff a r p)) = fun p => (c * r * r) * Dxx H (aff a r p) := by
  unfold Dxx
  rw [dir_x_aff (hH.differentiable (by norm_num)) a r c,
    dir_x_aff ((dir_smooth (k := 1) hH (1, 0)).differentiable (by norm_num)) a r (c * r)]

theorem Dtt_aff {H : ℝ × ℝ → ℂ} (hH : ContDiff ℝ (2 : ℕ) H) (a r : ℝ) (c : ℂ) :
    Dtt (fun p => c * H (aff a r p)) = fun p => (c * r * r) * Dtt H (aff a r p) := by
  unfold Dtt
  rw [dir_t_aff (hH.differentiable (by norm_num)) a r c,
    dir_t_aff ((dir_smooth (k := 1) hH (0, 1)).differentiable (by norm_num)) a r (c * r)]

/-- The normalized kernel satisfies the hypotheses of `kernel_series`. -/
theorem Admissible.normalize {a r D : ℝ} (hr : 0 < r) {w : ℝ → ℝ → ℂ}
    (h : Admissible a r D w) :
    Good 4 (fun p : ℝ × ℝ => w (a + r * p.1) (r * p.2)) ∧
    (∀ p : ℝ × ℝ, ‖w (a + r * p.1) (r * p.2)‖ ≤ D) ∧
    (∀ p, ‖Dxx (fun p : ℝ × ℝ => w (a + r * p.1) (r * p.2)) p‖ ≤ D) ∧
    (∀ p, ‖Dtt (fun p : ℝ × ℝ => w (a + r * p.1) (r * p.2)) p‖ ≤ D) ∧
    (∀ p, ‖Dtt (Dxx fun p : ℝ × ℝ => w (a + r * p.1) (r * p.2)) p‖ ≤ D) ∧
    (∀ x t, w (a + r * x) (r * t) ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo (0 : ℝ) 1) := by
  set W : ℝ × ℝ → ℂ := fun p => w p.1 p.2 with hW
  have hW4 : ContDiff ℝ (4 : ℕ) W := by exact_mod_cast h.smooth
  have hW2 : ContDiff ℝ (2 : ℕ) W := hW4.of_le (by norm_num)
  have hWxx : ContDiff ℝ (2 : ℕ) (Dxx W) :=
    dir_smooth (k := 2) (dir_smooth (k := 3) hW4 (1, 0)) (1, 0)
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have e0 : (fun p : ℝ × ℝ => w (a + r * p.1) (r * p.2)) =
      fun p => (1 : ℂ) * W (aff a r p) := by
    funext p
    rw [one_mul]
    rfl
  have hsupp : ∀ x t, w (a + r * x) (r * t) ≠ 0 →
      ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo (0 : ℝ) 1 := by
    intro x t hne j
    have hj := h.supp _ _ hne j
    have e : a + r * x + ((j : ℕ) : ℝ) * (r * t) = a + r * (x + ((j : ℕ) : ℝ) * t) := by ring
    rw [e] at hj
    constructor
    · by_contra hle
      have := mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.1 hle)
      linarith [hj.1]
    · by_contra hle
      have := mul_le_mul_of_nonneg_left (not_lt.1 hle) hr.le
      linarith [hj.2]
  refine ⟨⟨?_, ?_⟩, fun p => h.b0 (a + r * p.1, r * p.2), ?_, ?_, ?_, hsupp⟩
  · rw [e0]
    exact contDiff_const.mul (hW4.comp (aff_contDiff a r 4))
  · refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
    rintro ⟨x, t⟩ hp
    have hj := hsupp x t (Function.mem_support.1 hp)
    have h0 := hj 0
    have h1 := hj 1
    have a0 : x + (((0 : Fin 4) : ℕ) : ℝ) * t = x := by simp
    have a1 : x + (((1 : Fin 4) : ℕ) : ℝ) * t = x + t := by simp
    rw [a0] at h0
    rw [a1] at h1
    exact ⟨⟨by linarith [h0.1], h0.2.le⟩,
      ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩⟩
  · intro p
    rw [e0, Dxx_aff hW2]
    show ‖(1 * (r : ℂ) * r) * Dxx W (aff a r p)‖ ≤ D
    rw [norm_mul, norm_mul, norm_mul, norm_one, hrn]
    calc 1 * r * r * ‖Dxx W (aff a r p)‖ = r ^ 2 * ‖Dxx W (aff a r p)‖ := by ring
      _ ≤ D := h.bx _
  · intro p
    rw [e0, Dtt_aff hW2]
    show ‖(1 * (r : ℂ) * r) * Dtt W (aff a r p)‖ ≤ D
    rw [norm_mul, norm_mul, norm_mul, norm_one, hrn]
    calc 1 * r * r * ‖Dtt W (aff a r p)‖ = r ^ 2 * ‖Dtt W (aff a r p)‖ := by ring
      _ ≤ D := h.bt _
  · intro p
    rw [e0, Dxx_aff hW2, Dtt_aff hWxx]
    show ‖(1 * (r : ℂ) * r * r * r) * Dtt (Dxx W) (aff a r p)‖ ≤ D
    simp only [norm_mul, norm_one, hrn]
    calc 1 * r * r * r * r * ‖Dtt (Dxx W) (aff a r p)‖ =
          r ^ 4 * ‖Dtt (Dxx W) (aff a r p)‖ := by ring
      _ ≤ D := h.bxt _

/-- The input normalized from `I = [a, a + r)` to `[0, 1)`. -/
def nrm (a r : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun y => f (a + r * y)

/-- **Lemma 4.11, first bound.**  For an admissible kernel on `I = [a, a + r)`, with `R, g` in
slots `σ 0, σ 1`, vanishing off `I` and in `L²(I)`, and bounded functions in slots `σ 2, σ 3`:
`|H_I(z)| ≤ 256 Cq² D · ‖R‖_{2,I} ‖g‖_{U(I)} ‖b‖_∞ ‖c‖_∞`.
Norms on `I` are those of the normalized functions, as in the paper. -/
theorem lemma_4_11_first [Fact ((0 : ℝ) < 16)]
    [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
    [MeasurableSub₂ (AddCircle (16 : ℝ))] [MeasurableConstSMul ℤ (AddCircle (16 : ℝ))]
    [(AddCircle.haarAddCircle (T := (16 : ℝ))).IsNegInvariant]
    {a r D : ℝ} (hr : 0 < r) {w : ℝ → ℝ → ℂ} (hw : Admissible a r D w)
    (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ) (hz : ∀ j, Measurable (z j))
    (hR0 : ∀ x, x ∉ Ico a (a + r) → z (σ 0) x = 0)
    (hg0 : ∀ x, x ∉ Ico a (a + r) → z (σ 1) x = 0)
    (hR2 : eLpNorm (nrm a r (z (σ 0))) 2 (volume.restrict (Ico 0 1)) < ⊤)
    (hg2 : eLpNorm (nrm a r (z (σ 1))) 2 (volume.restrict (Ico 0 1)) < ⊤)
    {Mb Mc : ℝ} (hMb : 0 < Mb) (hMc : 0 < Mc) (hb1 : ∀ y, ‖z (σ 2) y‖ ≤ Mb)
    (hc1 : ∀ y, ‖z (σ 3) y‖ ≤ Mc) :
    ‖LocalForm.HI r w z‖ₑ ≤ 256 * (ENNReal.ofReal (Cq ^ 2 * D) *
      (eLpNorm (nrm a r (z (σ 0))) 2 (volume.restrict (Ico 0 1)) *
        Cube.unorm AddCircle.haarAddCircle (Cube.ext16 (nrm a r (z (σ 1)))) *
          ENNReal.ofReal Mb * ENNReal.ofReal Mc)) := by
  obtain ⟨hG, b0, bx, bt, bxt, hsupp⟩ := hw.normalize hr
  set F : ℝ × ℝ → ℂ := fun p => w (a + r * p.1) (r * p.2) with hF
  have hbd := A2_bound hG b0 bx bt bxt
  obtain ⟨hs, htot⟩ := coeff_sum hbd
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
  have mwc : Measurable fun p : AddCircle (16 : ℝ) × AddCircle (16 : ℝ) =>
      F (rep p.1, rep p.2) :=
    hG.smooth.continuous.measurable.comp
      ((rep_measurable.comp measurable_fst).prodMk (rep_measurable.comp measurable_snd))
  have hser : ∀ p : AddCircle (16 : ℝ) × AddCircle (16 : ℝ), F (rep p.1, rep p.2) =
      ∑' m : ℤ × ℤ, A2 F m.1 m.2 * (fourier m.1 p.1 * fourier m.2 p.2) := by
    intro p
    have h := kernel_series hG b0 bx bt bxt (rep_mem p.1) (rep_mem p.2)
    rw [coe_rep, coe_rep] at h
    exact h
  have hwc : ∀ x ∈ box, ∀ t ∈ box,
      F (rep (x : AddCircle (16 : ℝ)), rep (t : AddCircle (16 : ℝ))) =
        w (a + r * x) (r * t) := by
    intro x hx t ht
    rw [rep_coe hx, rep_coe ht]
  have hmain := HI_first_bound σ (fun x t => w (a + r * x) (r * t)) (fun j => nrm a r (z j))
    hsupp (fun m => A2 F m.1 m.2) hs mwc hser hwc hzm (hout hR0) (hout hg0) hR2 hg2 hMb hMc
    (fun y => hb1 _) (fun y => hc1 _)
  rw [HI_scale hr a w z]
  exact hmain.trans (mul_le_mul' le_rfl (mul_le_mul' htot le_rfl))

end

end OpenAI086.Manuscript.VonNeumann

#print axioms OpenAI086.Manuscript.VonNeumann.lemma_4_11_first
