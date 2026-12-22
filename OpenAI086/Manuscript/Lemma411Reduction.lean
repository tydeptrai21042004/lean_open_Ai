import OpenAI086.Manuscript.Lemma411

/-!
# Lemma 4.11, first bound: from slots and Fourier modes to the circle averages

The proof on p. 27 has two reductions before the three Cauchy–Schwarz steps:

* **Slots.** With `R` in slot `j`, `g` in slot `i`, `b, c` in slots `k, ℓ`, the substitution
  `x ↦ x - j t` turns the progression integral into `Φ` with `α = i - j`, `β = k - j`,
  `γ = ℓ - j` (`slots_eq_Phi`).
* **Fourier modes of the kernel.** A character `e(n₁x + n₂t)` of `(x, t)` is distributed among
  the slots (`x = y₀`, `t = y₁ - y₀`; `phase_split`). Multiplying an input by a character
  preserves its `L²` and supremum norms and its `U³` norm (`unorm_char`, `eLpNorm_char`).
  So every Fourier term obeys the circle bound, and the bound for a kernel with Fourier
  coefficients `a_m` carries the factor `∑ |a_m|` (`kernel_bound`).

Here the kernel is a finite trigonometric sum; for the paper's absolutely convergent
Fourier series one passes to the limit in `∑ |a_m| < ∞`.
-/

namespace OpenAI086.Manuscript.VonNeumann

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G] [MeasurableConstSMul ℤ G]

/-! ### Characters -/

/-- A unimodular additive character. -/
def IsChar (χ : G → ℂ) : Prop := (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ x, ‖χ x‖ = 1

theorem IsChar.mul_conj_self {χ : G → ℂ} (hχ : IsChar χ) (x : G) : χ x * conj (χ x) = 1 := by
  rw [Complex.mul_conj', hχ.2 x]
  simp

theorem IsChar.mul_conj {χ ψ : G → ℂ} (hχ : IsChar χ) (hψ : IsChar ψ) :
    IsChar fun x => χ x * conj (ψ x) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [hχ.1, hψ.1, map_mul]
    ring
  · rw [norm_mul, Complex.norm_conj, hχ.2, hψ.2, one_mul]

theorem isChar_one : IsChar (fun _ : G => (1 : ℂ)) :=
  ⟨fun _ _ => (one_mul _).symm, fun _ => norm_one⟩

/-- **Distributing a character of `(x, t)` among slots `0` and `1`**:
`χ₁(x) χ₂(t) = (χ₁ conj χ₂)(y₀) · χ₂(y₁)` with `y₀ = x`, `y₁ = x + t`. -/
theorem phase_split {χ₁ χ₂ : G → ℂ} (hχ₂ : IsChar χ₂) (x t : G) :
    χ₁ x * χ₂ t = (χ₁ x * conj (χ₂ x)) * χ₂ (x + t) := by
  rw [hχ₂.1, show χ₁ x * conj (χ₂ x) * (χ₂ x * χ₂ t) = χ₁ x * χ₂ t * (χ₂ x * conj (χ₂ x)) by
    ring, hχ₂.mul_conj_self, mul_one]

/-- A character does not change the cube integrand. -/
theorem cubeTerm_char {χ : G → ℂ} (hχ : IsChar χ) (g : G → ℂ) (x a b c : G) :
    Cube.cubeTerm (fun _ _ _ y => χ y * g y) (x, a, b, c) =
      Cube.cubeTerm (fun _ _ _ => g) (x, a, b, c) := by
  calc Cube.cubeTerm (fun _ _ _ y => χ y * g y) (x, a, b, c)
      = ((χ x * conj (χ x)) ^ 4 * (χ a * conj (χ a)) ^ 2 * (χ b * conj (χ b)) ^ 2 *
          (χ c * conj (χ c)) ^ 2) * Cube.cubeTerm (fun _ _ _ => g) (x, a, b, c) := by
        simp only [Cube.cubeTerm, Cube.FA, Cube.FB, map_mul, hχ.1]
        ring
    _ = Cube.cubeTerm (fun _ _ _ => g) (x, a, b, c) := by
        rw [hχ.mul_conj_self x, hχ.mul_conj_self a, hχ.mul_conj_self b, hχ.mul_conj_self c]
        ring

theorem gowers8_char (μ : Measure G) {χ : G → ℂ} (hχ : IsChar χ) (g : G → ℂ) :
    Cube.gowers8 μ (fun y => χ y * g y) = Cube.gowers8 μ g := by
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  obtain ⟨x, a, b, c⟩ := z
  exact cubeTerm_char hχ g x a b c

/-- **Modulation by a character preserves `‖·‖_U`.** -/
theorem unorm_char (μ : Measure G) {χ : G → ℂ} (hχ : IsChar χ) (g : G → ℂ) :
    Cube.unorm μ (fun y => χ y * g y) = Cube.unorm μ g := by
  unfold Cube.unorm
  rw [gowers8_char μ hχ]

theorem norm_char_mul {ψ : G → ℂ} (hψ : ∀ y, ‖ψ y‖ = 1) (f : G → ℂ) (y : G) :
    ‖ψ y * f y‖ = ‖f y‖ := by
  rw [norm_mul, hψ y, one_mul]

/-- **Modulation by a unimodular function preserves `‖·‖₂`.** -/
theorem eLpNorm_char (μ : Measure G) {ψ f : G → ℂ} (hψm : Measurable ψ)
    (hψ : ∀ y, ‖ψ y‖ = 1) (hf : Measurable f) :
    eLpNorm (fun y => ψ y * f y) 2 μ = eLpNorm f 2 μ :=
  eLpNorm_congr_norm_ae (hψm.mul hf).aestronglyMeasurable hf.aestronglyMeasurable
    (ae_of_all _ fun y => norm_char_mul hψ f y)

/-! ### Slots -/

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- `integral_shift` for any bound `M`. -/
theorem integral_shiftM {F : G → G → ℂ} (hF : Measurable fun p : G × G => F p.1 p.2) (M : ℝ)
    (hM : ∀ x t, ‖F x t‖ ≤ M) (n : ℤ) :
    ∫ x, ∫ t, F (x + n • t) t ∂μ ∂μ = ∫ x, ∫ t, F x t ∂μ ∂μ := by
  have hs : Measurable fun p : G × G => F (p.1 + n • p.2) p.2 :=
    hF.comp ((measurable_fst.add (measurable_snd.const_smul n)).prodMk measurable_snd)
  rw [integral_integral_swap (Integrable.of_bound hs.aestronglyMeasurable M
      (ae_of_all _ fun p => hM _ _)),
    integral_integral_swap (Integrable.of_bound hF.aestronglyMeasurable M
      (ae_of_all _ fun p => hM _ _))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show ∫ x, F (x + n • t) t ∂μ = ∫ x, F x t ∂μ
  calc ∫ x, F (x + n • t) t ∂μ = ∫ x, (fun y => F y t) (n • t + x) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => by
          show F (x + n • t) t = F (n • t + x) t
          rw [add_comm])
    _ = ∫ y, F y t ∂μ := integral_add_left_eq_self (fun y => F y t) (n • t)

/-- **The slot reduction**: `∫∫ R(x+jt) g(x+it) b(x+kt) c(x+ℓt) = Φ_{i-j, k-j, ℓ-j}`. -/
theorem slots_eq_Phi (R g b c : G → ℂ) (hR : Measurable R) (hg : Measurable g)
    (hb : Measurable b) (hc : Measurable c) {MR Mg Mb Mc : ℝ} (hMR : 0 ≤ MR) (hMg : 0 ≤ Mg) (hMb : 0 ≤ Mb)
    (hR1 : ∀ y, ‖R y‖ ≤ MR) (hg1 : ∀ y, ‖g y‖ ≤ Mg) (hb1 : ∀ y, ‖b y‖ ≤ Mb)
    (hc1 : ∀ y, ‖c y‖ ≤ Mc) (j i k ℓ : ℤ) :
    ∫ x, ∫ t, R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t)) ∂μ ∂μ =
      Phi μ (i - j) (k - j) (ℓ - j) R g b c := by
  have hF : Measurable fun p : G × G => R p.1 * (g (p.1 + (i - j) • p.2) *
      b (p.1 + (k - j) • p.2) * c (p.1 + (ℓ - j) • p.2)) := by fun_prop
  have hFb : ∀ x t, ‖R x * (g (x + (i - j) • t) * b (x + (k - j) • t) *
      c (x + (ℓ - j) • t))‖ ≤ MR * (Mg * Mb * Mc) := by
    intro x t
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (hR1 _) (mul_le_mul (mul_le_mul (hg1 _) (hb1 _) (norm_nonneg _) hMg)
      (hc1 _) (norm_nonneg _) (mul_nonneg hMg hMb)) (by positivity) hMR
  have e : ∀ x t, R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t)) =
      R (x + j • t) * (g (x + j • t + (i - j) • t) * b (x + j • t + (k - j) • t) *
        c (x + j • t + (ℓ - j) • t)) := by
    intro x t
    have a1 : x + j • t + (i - j) • t = x + i • t := by rw [sub_smul]; abel
    have a2 : x + j • t + (k - j) • t = x + k • t := by rw [sub_smul]; abel
    have a3 : x + j • t + (ℓ - j) • t = x + ℓ • t := by rw [sub_smul]; abel
    rw [a1, a2, a3]
  calc ∫ x, ∫ t, R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t)) ∂μ ∂μ
      = ∫ x, ∫ t, R (x + j • t) * (g (x + j • t + (i - j) • t) * b (x + j • t + (k - j) • t) *
          c (x + j • t + (ℓ - j) • t)) ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => e x t))
    _ = Phi μ (i - j) (k - j) (ℓ - j) R g b c :=
        integral_shiftM μ (F := fun x t => R x * (g (x + (i - j) • t) * b (x + (k - j) • t) *
          c (x + (ℓ - j) • t))) hF _ hFb j

/-! ### One Fourier mode, and a trigonometric kernel -/

variable (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
include hsc

/-- **One Fourier mode**: if the character `χ₁(x) χ₂(t)` is distributed among the slots as
`ψ_R(y_j) ψ_g(y_i) ψ_b(y_k) ψ_c(y_ℓ)`, the mode obeys the circle bound. -/
theorem mode_bound (R g b c : G → ℂ) (hR : Measurable R) (hg : Measurable g)
    (hb : Measurable b) (hc : Measurable c) {MR Mg Mb Mc : ℝ} (hMR : 0 ≤ MR) (hMg : 0 < Mg)
    (hMb : 0 < Mb) (hMc : 0 < Mc) (hR1 : ∀ y, ‖R y‖ ≤ MR) (hg1 : ∀ y, ‖g y‖ ≤ Mg)
    (hb1 : ∀ y, ‖b y‖ ≤ Mb) (hc1 : ∀ y, ‖c y‖ ≤ Mc) {j i k ℓ : ℤ} (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ ℓ) (χ₁ χ₂ ψR ψg ψb ψc : G → ℂ) (hψR : IsChar ψR) (hψg : IsChar ψg)
    (hψb : IsChar ψb) (hψc : IsChar ψc) (mψR : Measurable ψR) (mψg : Measurable ψg)
    (mψb : Measurable ψb) (mψc : Measurable ψc)
    (hphase : ∀ x t, ψR (x + j • t) * ψg (x + i • t) * ψb (x + k • t) * ψc (x + ℓ • t) =
      χ₁ x * χ₂ t) :
    ‖∫ x, ∫ t, (χ₁ x * χ₂ t) *
        (R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t))) ∂μ ∂μ‖ₑ ≤
      eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc := by
  set R' : G → ℂ := fun y => ψR y * R y
  set g' : G → ℂ := fun y => ψg y * g y
  set b' : G → ℂ := fun y => ψb y * b y
  set c' : G → ℂ := fun y => ψc y * c y
  have e : ∫ x, ∫ t, (χ₁ x * χ₂ t) *
        (R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t))) ∂μ ∂μ =
      ∫ x, ∫ t, R' (x + j • t) * (g' (x + i • t) * b' (x + k • t) * c' (x + ℓ • t)) ∂μ ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t => by
      show (χ₁ x * χ₂ t) * (R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t))) =
        ψR (x + j • t) * R (x + j • t) * (ψg (x + i • t) * g (x + i • t) *
          (ψb (x + k • t) * b (x + k • t)) * (ψc (x + ℓ • t) * c (x + ℓ • t)))
      rw [← hphase]
      ring))
  have b1 : ∀ y, ‖R' y‖ ≤ MR := fun y => (norm_char_mul hψR.2 R y).le.trans (hR1 y)
  have b2 : ∀ y, ‖g' y‖ ≤ Mg := fun y => (norm_char_mul hψg.2 g y).le.trans (hg1 y)
  have b3 : ∀ y, ‖b' y‖ ≤ Mb := fun y => (norm_char_mul hψb.2 b y).le.trans (hb1 y)
  have b4 : ∀ y, ‖c' y‖ ≤ Mc := fun y => (norm_char_mul hψc.2 c y).le.trans (hc1 y)
  rw [e, slots_eq_Phi μ R' g' b' c' (mψR.mul hR) (mψg.mul hg) (mψb.mul hb) (mψc.mul hc)
      hMR hMg.le hMb.le b1 b2 b3 b4 j i k ℓ,
    ← eLpNorm_char μ mψR hψR.2 hR, ← unorm_char μ hψg g]
  exact vonNeumann μ hsc R' g' b' c' (mψR.mul hR) (mψg.mul hg) (mψb.mul hb) (mψc.mul hc)
    hMg hMb hMc b2 b3 b4 (by omega) (by omega) (by omega)

/-- **Lemma 4.11, first bound, for a trigonometric kernel**:
`w(x,t) = ∑_m a_m χ₁ₘ(x) χ₂ₘ(t)` with each mode distributed among the slots gives
`|∫∫ w · R(y_j) g(y_i) b(y_k) c(y_ℓ)| ≤ (∑ |a_m|) ‖R‖₂ ‖g‖_U ‖b‖_∞ ‖c‖_∞`. -/
theorem kernel_bound {ι : Type*} (S : Finset ι) (a : ι → ℂ) (R g b c : G → ℂ)
    (hR : Measurable R) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
    {MR Mg Mb Mc : ℝ} (hMR : 0 ≤ MR) (hMg : 0 < Mg) (hMb : 0 < Mb) (hMc : 0 < Mc)
    (hR1 : ∀ y, ‖R y‖ ≤ MR) (hg1 : ∀ y, ‖g y‖ ≤ Mg) (hb1 : ∀ y, ‖b y‖ ≤ Mb)
    (hc1 : ∀ y, ‖c y‖ ≤ Mc) {j i k ℓ : ℤ} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ ℓ)
    (χ₁ χ₂ ψR ψg ψb ψc : ι → G → ℂ) (hχ₁ : ∀ m, IsChar (χ₁ m)) (hχ₂ : ∀ m, IsChar (χ₂ m))
    (mχ₁ : ∀ m, Measurable (χ₁ m)) (mχ₂ : ∀ m, Measurable (χ₂ m))
    (hψR : ∀ m, IsChar (ψR m)) (hψg : ∀ m, IsChar (ψg m)) (hψb : ∀ m, IsChar (ψb m))
    (hψc : ∀ m, IsChar (ψc m)) (mψR : ∀ m, Measurable (ψR m)) (mψg : ∀ m, Measurable (ψg m))
    (mψb : ∀ m, Measurable (ψb m)) (mψc : ∀ m, Measurable (ψc m))
    (hphase : ∀ m x t, ψR m (x + j • t) * ψg m (x + i • t) * ψb m (x + k • t) *
      ψc m (x + ℓ • t) = χ₁ m x * χ₂ m t) :
    ‖∫ x, ∫ t, (∑ m ∈ S, a m * (χ₁ m x * χ₂ m t)) *
        (R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t))) ∂μ ∂μ‖ₑ ≤
      (∑ m ∈ S, ‖a m‖ₑ) *
        (eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc) := by
  set P : G → G → ℂ := fun x t => R (x + j • t) * (g (x + i • t) * b (x + k • t) *
    c (x + ℓ • t)) with hP
  set f : ι → G → G → ℂ := fun m x t => a m * ((χ₁ m x * χ₂ m t) * P x t) with hf
  have hPm : Measurable fun p : G × G => P p.1 p.2 := by
    simp only [hP]
    fun_prop
  have hPb : ∀ x t, ‖P x t‖ ≤ MR * (Mg * Mb * Mc) := by
    intro x t
    simp only [hP]
    rw [norm_mul, norm_mul, norm_mul]
    exact mul_le_mul (hR1 _) (mul_le_mul (mul_le_mul (hg1 _) (hb1 _) (norm_nonneg _) hMg.le)
      (hc1 _) (norm_nonneg _) (mul_nonneg hMg.le hMb.le)) (by positivity) hMR
  have hfm : ∀ m, Measurable fun p : G × G => f m p.1 p.2 := fun m => by
    have h1 := mχ₁ m
    have h2 := mχ₂ m
    exact measurable_const.mul (((h1.comp measurable_fst).mul (h2.comp measurable_snd)).mul hPm)
  have hfb : ∀ m x t, ‖f m x t‖ ≤ ‖a m‖ * (MR * (Mg * Mb * Mc)) := by
    intro m x t
    simp only [hf]
    rw [norm_mul, norm_mul, norm_mul, (hχ₁ m).2, (hχ₂ m).2, one_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (hPb x t) (norm_nonneg _)
  have hinner : ∀ x, ∀ m ∈ S, Integrable (fun t => f m x t) μ := fun x m _ =>
    Integrable.of_bound ((hfm m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      _ (ae_of_all _ fun t => hfb m x t)
  have houter : ∀ m ∈ S, Integrable (fun x => ∫ t, f m x t ∂μ) μ := fun m _ =>
    Integrable.of_bound (meas_param μ (hfm m)).aestronglyMeasurable (‖a m‖ * (MR * (Mg * Mb * Mc)))
      (ae_of_all _ fun x => by
        have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun t => hfb m x t)
        rwa [probReal_univ, mul_one] at h)
  have e1 : ∫ x, ∫ t, (∑ m ∈ S, a m * (χ₁ m x * χ₂ m t)) * P x t ∂μ ∂μ =
      ∑ m ∈ S, ∫ x, ∫ t, f m x t ∂μ ∂μ := by
    rw [← integral_finsetSum S houter]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ∫ t, (∑ m ∈ S, a m * (χ₁ m x * χ₂ m t)) * P x t ∂μ = ∑ m ∈ S, ∫ t, f m x t ∂μ
    rw [← integral_finsetSum S (hinner x)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show (∑ m ∈ S, a m * (χ₁ m x * χ₂ m t)) * P x t = ∑ m ∈ S, a m * ((χ₁ m x * χ₂ m t) * P x t)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have e2 : ∀ m, ∫ x, ∫ t, f m x t ∂μ ∂μ =
      a m * ∫ x, ∫ t, (χ₁ m x * χ₂ m t) * P x t ∂μ ∂μ := fun m => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact integral_const_mul _ _
  show ‖∫ x, ∫ t, (∑ m ∈ S, a m * (χ₁ m x * χ₂ m t)) * P x t ∂μ ∂μ‖ₑ ≤ _
  rw [e1, Finset.sum_mul]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [e2, enorm_mul]
  exact mul_le_mul' le_rfl (mode_bound μ hsc R g b c hR hg hb hc hMR hMg hMb hMc hR1 hg1 hb1
    hc1 hij hik hil (χ₁ m) (χ₂ m) (ψR m) (ψg m) (ψb m) (ψc m) (hψR m) (hψg m) (hψb m) (hψc m)
    (mψR m) (mψg m) (mψb m) (mψc m) (hphase m))

end

end OpenAI086.Manuscript.VonNeumann

#print axioms OpenAI086.Manuscript.VonNeumann.kernel_bound
