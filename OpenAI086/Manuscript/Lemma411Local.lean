import OpenAI086.Manuscript.Lemma411Series
import OpenAI086.Manuscript.Lemma21_411
import OpenAI086.Manuscript.Lemma48Interval

/-!
# Lemma 4.11, first bound, for the local form `H_I` (p. 27)

This file transfers the circle estimate `VonNeumann.Lam_L2` to the local form.

* `HI_scale` — "Normalize `I = [0,1)`": `H_I` at scale `r` with left endpoint `a` equals `H` at
  scale one for the rescaled kernel `w(a + r x, r t)` and inputs `z_j(a + r y)`.
* `integral_box` — a function on `ℝ` vanishing off `(-8, 8]` integrates to `16` times the Haar
  integral of the corresponding function on `T₁₆`.
* `HI_eq_circle` — for a kernel supported where all `x + jt ∈ (0,1)`, `H` at scale one is
  `256` times the kernel form on `T₁₆ × T₁₆` with the inputs extended by zero.
* `circleModes` — the characters `e(m₁x/16) e(m₂t/16)`, distributed among slots `0` and `1`.
* `HI_first_bound` — **Lemma 4.11, first bound**, for `R, g ∈ L²[0,1)` in any two slots and
  bounded functions in the others:
  `|H(z)| ≤ 256 (∑|a_m|) ‖R‖_{2,[0,1)} ‖g‖_U ‖b‖_∞ ‖c‖_∞`.

The hypothesis on the kernel is that on the box `(-8,8]²` it equals an absolutely convergent
Fourier series with coefficients `a_m`. The paper gets this, with `∑|a_m|` bounded by a constant,
from the derivative bounds of an admissible kernel; that step is not proved here.
-/

namespace OpenAI086.Manuscript.VonNeumann

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

/-! ### Rescaling -/

/-- `∫ K(a + r x) dx = r⁻¹ ∫ K`. -/
theorem integral_affine (K : ℝ → ℂ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x, K (a + r * x) = ((r⁻¹ : ℝ) : ℂ) * ∫ x, K x := by
  have h1 : ∫ x, K (a + r * x) = |r⁻¹| • ∫ y, K (a + y) :=
    Measure.integral_comp_mul_left (fun y => K (a + y)) r
  rw [h1, integral_add_left_eq_self K a, abs_of_pos (inv_pos.2 hr), Complex.real_smul]

/-- **Normalization of the interval.** -/
theorem HI_scale {r : ℝ} (hr : 0 < r) (a : ℝ) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) :
    LocalForm.HI r w z =
      LocalForm.HI 1 (fun x t => w (a + r * x) (r * t)) (fun j y => z j (a + r * y)) := by
  set f : ℝ → ℝ → ℂ := fun x t => w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) with hf
  have hpt : ∀ x t, w (a + r * x) (r * t) *
      ∏ j : Fin 4, z j (a + r * (x + ((j : ℕ) : ℝ) * t)) = f (a + r * x) (r * t) := by
    intro x t
    simp only [hf]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    ring
  have hin : ∀ X : ℝ, ∫ t, f X (r * t) = ((r⁻¹ : ℝ) : ℂ) * ∫ t, f X t := by
    intro X
    have h := integral_affine (f X) 0 hr
    simpa only [zero_add] using h
  have hdouble : ∫ x, ∫ t, f (a + r * x) (r * t) =
      ((r⁻¹ : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, f x t) := by
    calc ∫ x, ∫ t, f (a + r * x) (r * t)
        = ∫ x, ((r⁻¹ : ℝ) : ℂ) * ∫ t, f (a + r * x) t :=
          integral_congr_ae (ae_of_all _ fun x => hin (a + r * x))
      _ = ((r⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, f (a + r * x) t := integral_const_mul _ _
      _ = _ := by rw [integral_affine (fun X => ∫ t, f X t) a hr]
  show (((r ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, f x t =
    ((((1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, ∫ t, w (a + r * x) (r * t) *
      ∏ j : Fin 4, z j (a + r * (x + ((j : ℕ) : ℝ) * t))
  simp only [hpt]
  rw [hdouble]
  push_cast
  ring

/-! ### From the line to the circle -/

variable [Fact ((0 : ℝ) < 16)]

/-- `(-8, 8]`, written as one period. -/
def box : Set ℝ := Ioc (-8 : ℝ) (-8 + 16)

theorem mem_box {x : ℝ} (h1 : -8 < x) (h2 : x ≤ 8) : x ∈ box :=
  ⟨h1, by linarith⟩

theorem integral_box {f : ℝ → ℂ} {F : AddCircle (16 : ℝ) → ℂ} (h0 : ∀ x, x ∉ box → f x = 0)
    (hF : ∀ x ∈ box, F (x : AddCircle (16 : ℝ)) = f x) :
    ∫ x, f x = 16 * ∫ y, F y ∂AddCircle.haarAddCircle := by
  have h16 : (16 : ℂ) * (((16 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast
    norm_num
  calc ∫ x, f x = ∫ x in box, f x := (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
    _ = ∫ x in box, F (x : AddCircle (16 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx => (hF x hx).symm
    _ = ∫ y, F y := AddCircle.integral_preimage 16 (-8) F
    _ = 16 * ∫ y, F y ∂AddCircle.haarAddCircle := by
        rw [AddCircle.integral_haarAddCircle, Complex.real_smul, ← mul_assoc, h16, one_mul]

/-- The extension by zero is measurable. -/
theorem ext16_measurable {g : ℝ → ℂ} (hg : Measurable g) : Measurable (Cube.ext16 g) := by
  have h : Measurable fun y : AddCircle (16 : ℝ) =>
      g ((AddCircle.measurableEquivIoc (16 : ℝ) 0 y : Ioc (0 : ℝ) (0 + 16)) : ℝ) :=
    hg.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16 : ℝ) 0).measurable)
  exact h

theorem ext16_bound {g : ℝ → ℂ} {M : ℝ} (h : ∀ y, ‖g y‖ ≤ M) (y : AddCircle (16 : ℝ)) :
    ‖Cube.ext16 g y‖ ≤ M :=
  h _

theorem ext16_coe (g : ℝ → ℂ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Cube.ext16 g (y : AddCircle (16 : ℝ)) = g y :=
  AddCircle.liftIoc_coe_apply ⟨hy.1, by linarith [hy.2]⟩

/-- **`H` at scale one as a form on `T₁₆ × T₁₆`.** -/
theorem HI_eq_circle (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ)
    (wc : AddCircle (16 : ℝ) × AddCircle (16 : ℝ) → ℂ)
    (hsupp : ∀ x t, w x t ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo (0 : ℝ) 1)
    (hwc : ∀ x ∈ box, ∀ t ∈ box, wc ((x : AddCircle (16 : ℝ)), (t : AddCircle (16 : ℝ))) = w x t) :
    LocalForm.HI 1 w z = 256 * ∫ x, ∫ t, wc (x, t) *
      ∏ j : Fin 4, Cube.ext16 (z j) (x + ((j : ℕ) : ℤ) • t)
        ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle := by
  -- the support of the kernel lies in the box
  have hbox : ∀ x t, w x t ≠ 0 → x ∈ box ∧ t ∈ box := by
    intro x t h
    have h0 := hsupp x t h 0
    have h1 := hsupp x t h 1
    have e0 : x + (((0 : Fin 4) : ℕ) : ℝ) * t = x := by simp
    have e1 : x + (((1 : Fin 4) : ℕ) : ℝ) * t = x + t := by simp
    rw [e0] at h0
    rw [e1] at h1
    exact ⟨mem_box (by linarith [h0.1]) (by linarith [h0.2]),
      mem_box (by linarith [h0.2, h1.1]) (by linarith [h0.1, h1.2])⟩
  have hpt : ∀ x ∈ box, ∀ t ∈ box, wc ((x : AddCircle (16 : ℝ)), (t : AddCircle (16 : ℝ))) *
      ∏ j : Fin 4, Cube.ext16 (z j)
        ((x : AddCircle (16 : ℝ)) + ((j : ℕ) : ℤ) • (t : AddCircle (16 : ℝ))) =
      w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) := by
    intro x hx t ht
    rw [hwc x hx t ht]
    by_cases h : w x t = 0
    · rw [h, zero_mul, zero_mul]
    · congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have e : (x : AddCircle (16 : ℝ)) + ((j : ℕ) : ℤ) • (t : AddCircle (16 : ℝ)) =
          ((x + ((j : ℕ) : ℝ) * t : ℝ) : AddCircle (16 : ℝ)) := by
        rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul, Int.cast_natCast]
      rw [e]
      exact ext16_coe (z j) (hsupp x t h j)
  set J : AddCircle (16 : ℝ) → ℂ := fun X => ∫ t, wc (X, t) *
    ∏ j : Fin 4, Cube.ext16 (z j) (X + ((j : ℕ) : ℤ) • t) ∂AddCircle.haarAddCircle with hJ
  have hinner : ∀ x ∈ box, ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) =
      16 * J (x : AddCircle (16 : ℝ)) := by
    intro x hx
    refine integral_box (F := fun T => wc ((x : AddCircle (16 : ℝ)), T) *
      ∏ j : Fin 4, Cube.ext16 (z j) ((x : AddCircle (16 : ℝ)) + ((j : ℕ) : ℤ) • T)) ?_ ?_
    · intro t ht
      have h : w x t = 0 := by
        by_contra hne
        exact ht (hbox x t hne).2
      show w x t * _ = 0
      rw [h, zero_mul]
    · intro t ht
      exact hpt x hx t ht
  have houter : ∫ x, ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) =
      16 * ∫ X, 16 * J X ∂AddCircle.haarAddCircle := by
    refine integral_box (F := fun X => 16 * J X) ?_ ?_
    · intro x hx
      have h : ∀ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) = 0 := by
        intro t
        have h0 : w x t = 0 := by
          by_contra hne
          exact hx (hbox x t hne).1
        rw [h0, zero_mul]
      show ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) = 0
      simp only [h, integral_zero]
    · intro x hx
      exact (hinner x hx).symm
  show ((((1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
      ∫ x, ∫ t, w x t * ∏ j : Fin 4, z j (x + ((j : ℕ) : ℝ) * t) =
    256 * ∫ X, J X ∂AddCircle.haarAddCircle
  rw [houter, integral_const_mul]
  push_cast
  ring

/-! ### The Fourier characters -/

variable [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
  [MeasurableSub₂ (AddCircle (16 : ℝ))] [MeasurableConstSMul ℤ (AddCircle (16 : ℝ))]

theorem isChar_fourier (n : ℤ) :
    IsChar (fun x : AddCircle (16 : ℝ) => (fourier n x : ℂ)) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · show ((AddCircle.toCircle (n • (x + y)) : Circle) : ℂ) =
      ((AddCircle.toCircle (n • x) : Circle) : ℂ) * ((AddCircle.toCircle (n • y) : Circle) : ℂ)
    rw [smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  · exact Circle.norm_coe _

theorem fourier_measurable (n : ℤ) :
    Measurable fun x : AddCircle (16 : ℝ) => (fourier n x : ℂ) :=
  (fourier n).continuous.measurable

/-- The factor of `χ₁(x) χ₂(t)` carried by slot `s`: `χ₁ conj χ₂` at `y₀ = x`, `χ₂` at
`y₁ = x + t`, and `1` at `y₂, y₃`. -/
def slotFactor (χ₁ χ₂ : AddCircle (16 : ℝ) → ℂ) (s : Fin 4) : AddCircle (16 : ℝ) → ℂ :=
  if s = 0 then fun x => χ₁ x * conj (χ₂ x) else if s = 1 then χ₂ else fun _ => 1

theorem slotFactor_isChar {χ₁ χ₂ : AddCircle (16 : ℝ) → ℂ} (h1 : IsChar χ₁) (h2 : IsChar χ₂)
    (s : Fin 4) : IsChar (slotFactor χ₁ χ₂ s) := by
  unfold slotFactor
  split_ifs
  · exact h1.mul_conj h2
  · exact h2
  · exact isChar_one

theorem slotFactor_measurable {χ₁ χ₂ : AddCircle (16 : ℝ) → ℂ} (h1 : Measurable χ₁)
    (h2 : Measurable χ₂) (s : Fin 4) : Measurable (slotFactor χ₁ χ₂ s) := by
  unfold slotFactor
  split_ifs
  · exact h1.mul (Complex.continuous_conj.measurable.comp h2)
  · exact h2
  · exact measurable_const

theorem slotFactor_prod {χ₁ χ₂ : AddCircle (16 : ℝ) → ℂ} (h2 : IsChar χ₂)
    (x t : AddCircle (16 : ℝ)) :
    ∏ s : Fin 4, slotFactor χ₁ χ₂ s (x + ((s : ℕ) : ℤ) • t) = χ₁ x * χ₂ t := by
  have e0 : slotFactor χ₁ χ₂ 0 = fun x => χ₁ x * conj (χ₂ x) := if_pos rfl
  have e1 : slotFactor χ₁ χ₂ 1 = χ₂ := by simp [slotFactor]
  have e2 : slotFactor χ₁ χ₂ 2 = fun _ => 1 := by simp [slotFactor]
  have e3 : slotFactor χ₁ χ₂ 3 = fun _ => 1 := by simp [slotFactor]
  have a0 : x + (((0 : Fin 4) : ℕ) : ℤ) • t = x := by simp
  have a1 : x + (((1 : Fin 4) : ℕ) : ℤ) • t = x + t := by simp
  rw [Fin.prod_univ_four, e0, e1, e2, e3, a0, a1, mul_one, mul_one]
  exact (phase_split h2 x t).symm

/-- The slot number occupied by the `r`-th input, as an integer. -/
def slot (σ : Equiv.Perm (Fin 4)) (r : Fin 4) : ℤ := ((σ r : ℕ) : ℤ)

theorem slot_ne (σ : Equiv.Perm (Fin 4)) {r s : Fin 4} (h : r ≠ s) : slot σ r ≠ slot σ s := by
  intro e
  apply h
  apply σ.injective
  apply Fin.ext
  unfold slot at e
  exact_mod_cast e

/-- **The Fourier modes on `T₁₆ × T₁₆`**, for the inputs `R, g, b, c` in slots
`σ 0, σ 1, σ 2, σ 3`. -/
def circleModes (σ : Equiv.Perm (Fin 4)) :
    Modes (ℤ × ℤ) (AddCircle (16 : ℝ)) (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3) where
  χ₁ m x := fourier m.1 x
  χ₂ m x := fourier m.2 x
  ψR m := slotFactor (fun x => fourier m.1 x) (fun x => fourier m.2 x) (σ 0)
  ψg m := slotFactor (fun x => fourier m.1 x) (fun x => fourier m.2 x) (σ 1)
  ψb m := slotFactor (fun x => fourier m.1 x) (fun x => fourier m.2 x) (σ 2)
  ψc m := slotFactor (fun x => fourier m.1 x) (fun x => fourier m.2 x) (σ 3)
  hχ₁ m := isChar_fourier m.1
  hχ₂ m := isChar_fourier m.2
  hψR m := slotFactor_isChar (isChar_fourier m.1) (isChar_fourier m.2) _
  hψg m := slotFactor_isChar (isChar_fourier m.1) (isChar_fourier m.2) _
  hψb m := slotFactor_isChar (isChar_fourier m.1) (isChar_fourier m.2) _
  hψc m := slotFactor_isChar (isChar_fourier m.1) (isChar_fourier m.2) _
  mχ₁ m := fourier_measurable m.1
  mχ₂ m := fourier_measurable m.2
  mψR m := slotFactor_measurable (fourier_measurable m.1) (fourier_measurable m.2) _
  mψg m := slotFactor_measurable (fourier_measurable m.1) (fourier_measurable m.2) _
  mψb m := slotFactor_measurable (fourier_measurable m.1) (fourier_measurable m.2) _
  mψc m := slotFactor_measurable (fourier_measurable m.1) (fourier_measurable m.2) _
  hphase m x t := by
    have h := slotFactor_prod (χ₁ := fun x => (fourier m.1 x : ℂ)) (isChar_fourier m.2) x t
    rw [← Equiv.prod_comp σ, Fin.prod_univ_four] at h
    exact h

/-- **Lemma 4.11, first bound, for `H_I` with `I` normalized to `[0,1)`.**  The inputs `R, g`
are `z (σ 0), z (σ 1)`; the bounded inputs are `z (σ 2), z (σ 3)`. -/
theorem HI_first_bound [(AddCircle.haarAddCircle (T := (16 : ℝ))).IsNegInvariant]
    (σ : Equiv.Perm (Fin 4)) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ)
    (hsupp : ∀ x t, w x t ≠ 0 → ∀ j : Fin 4, x + ((j : ℕ) : ℝ) * t ∈ Ioo (0 : ℝ) 1)
    (a : ℤ × ℤ → ℂ) (ha : Summable fun m => ‖a m‖)
    {wc : AddCircle (16 : ℝ) × AddCircle (16 : ℝ) → ℂ} (mwc : Measurable wc)
    (hser : ∀ p, wc p = ∑' m : ℤ × ℤ, a m * (fourier m.1 p.1 * fourier m.2 p.2))
    (hwc : ∀ x ∈ box, ∀ t ∈ box, wc ((x : AddCircle (16 : ℝ)), (t : AddCircle (16 : ℝ))) = w x t)
    (hz : ∀ j, Measurable (z j))
    (hR0 : ∀ x, x ∉ Ico (0 : ℝ) 1 → z (σ 0) x = 0) (hg0 : ∀ x, x ∉ Ico (0 : ℝ) 1 → z (σ 1) x = 0)
    (hR2 : eLpNorm (z (σ 0)) 2 (volume.restrict (Ico 0 1)) < ⊤)
    (hg2 : eLpNorm (z (σ 1)) 2 (volume.restrict (Ico 0 1)) < ⊤)
    {Mb Mc : ℝ} (hMb : 0 < Mb) (hMc : 0 < Mc) (hb1 : ∀ y, ‖z (σ 2) y‖ ≤ Mb)
    (hc1 : ∀ y, ‖z (σ 3) y‖ ≤ Mc) :
    ‖LocalForm.HI 1 w z‖ₑ ≤ 256 * ((∑' m, ‖a m‖ₑ) *
      (eLpNorm (z (σ 0)) 2 (volume.restrict (Ico 0 1)) *
        Cube.unorm AddCircle.haarAddCircle (Cube.ext16 (z (σ 1))) *
          ENNReal.ofReal Mb * ENNReal.ofReal Mc)) := by
  have mz : ∀ j, Measurable (Cube.ext16 (z j)) := fun j => ext16_measurable (hz j)
  have hRc := Cube.eLpNorm_ext16_le (z (σ 0)) (hz _) (mz _) hR0
  have hgc := Cube.eLpNorm_ext16_le (z (σ 1)) (hz _) (mz _) hg0
  have hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun y : AddCircle (16 : ℝ) => n • y)
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    fun _ hn => Measure.measurePreserving_zsmul _ hn
  have hmain := Lam_L2 AddCircle.haarAddCircle hsc (circleModes σ)
    (slot_ne σ (by decide)) (slot_ne σ (by decide)) (slot_ne σ (by decide)) a ha mwc hser
    (mz (σ 0)) (mz (σ 1)) (mz (σ 2)) (mz (σ 3)) hMb hMc (ext16_bound hb1) (ext16_bound hc1)
    (hRc.trans_lt hR2) (hgc.trans_lt hg2)
  have hW : ∀ p, ‖wc p‖ₑ ≤ ∑' m, ‖a m‖ₑ := fun p => by
    rw [hser p]
    exact enorm_tsum_le_tsum_enorm.trans
      (le_of_eq (tsum_congr fun m => kterm_enorm (circleModes σ) a m p))
  have hafin : ∑' m, ‖a m‖ₑ < ⊤ := by
    have e : ∑' m, ‖a m‖ₑ = ENNReal.ofReal (∑' m, ‖a m‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m => norm_nonneg _) ha]
      exact tsum_congr fun m => (ofReal_norm (a m)).symm
    rw [e]
    exact ENNReal.ofReal_lt_top
  have hen : ∀ {f : AddCircle (16 : ℝ) → ℂ} {M : ℝ}, (∀ y, ‖f y‖ ≤ M) →
      ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal M := fun {f M} h y => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h y)
  have hI := Itg_integrable AddCircle.haarAddCircle mwc (mz (σ 0)) (mz (σ 1)) (mz (σ 2))
    (mz (σ 3)) hW (hen (ext16_bound hb1)) (hen (ext16_bound hc1)) hafin ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top (hRc.trans_lt hR2) (hgc.trans_lt hg2)
    (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3)
  -- `H` is `256` times the circle form
  have e : LocalForm.HI 1 w z = 256 * Lam AddCircle.haarAddCircle wc (Cube.ext16 (z (σ 0)))
      (Cube.ext16 (z (σ 1))) (Cube.ext16 (z (σ 2))) (Cube.ext16 (z (σ 3)))
      (slot σ 0) (slot σ 1) (slot σ 2) (slot σ 3) := by
    rw [HI_eq_circle w z wc hsupp hwc]
    congr 1
    unfold Lam
    rw [integral_prod _ hI]
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => ?_))
    show wc (x, t) * ∏ j : Fin 4, Cube.ext16 (z j) (x + ((j : ℕ) : ℤ) • t) =
      wc (x, t) * (Cube.ext16 (z (σ 0)) (x + slot σ 0 • t) *
        (Cube.ext16 (z (σ 1)) (x + slot σ 1 • t) * Cube.ext16 (z (σ 2)) (x + slot σ 2 • t) *
          Cube.ext16 (z (σ 3)) (x + slot σ 3 • t)))
    rw [← Equiv.prod_comp σ, Fin.prod_univ_four]
    unfold slot
    ring
  have h256 : ‖(256 : ℂ)‖ₑ = 256 := by
    rw [← ofReal_norm, Complex.norm_ofNat]
    norm_num
  rw [e, enorm_mul, h256]
  refine mul_le_mul' le_rfl (hmain.trans (mul_le_mul' le_rfl ?_))
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' hRc le_rfl) le_rfl) le_rfl

end

end OpenAI086.Manuscript.VonNeumann

#print axioms OpenAI086.Manuscript.VonNeumann.HI_first_bound
