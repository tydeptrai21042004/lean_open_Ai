import OpenAI086.Manuscript.Lemma411Reduction
import OpenAI086.Manuscript.Lemma48L2
import OpenAI086.Manuscript.Lemma49Telescope

/-!
# Lemma 4.11, first bound: absolutely convergent kernels and `L²` inputs (p. 27)

`Lemma411Reduction.kernel_bound` treats a finite trigonometric kernel and bounded `R, g`.
The paper then says: "The argument starts with bounded inputs; the mixed-cube estimate in
Lemma 4.8 and `L²` approximation extend it to the stated class. Summing the kernel's absolutely
convergent Fourier series proves the first bound."  This file carries out both steps for

  `Lam w R g b c = ∫ w(x,t) R(x+jt) g(x+it) b(x+kt) c(x+ℓt) d(μ×μ)`.

* `Itg_lint` — the crude bound `∫ |…| ≤ W ‖R‖₂ ‖g‖₂ ‖b‖_∞ ‖c‖_∞`: each of `R, g` is evaluated at
  a translate of the base point, so Cauchy–Schwarz suffices.
* `Lam_series` — the kernel is `∑' m, a_m χ₁ₘ(x) χ₂ₘ(t)` with `∑ |a_m| < ∞`; `R, g` bounded.
* `Lam_L2` — **the same bound for all `R, g ∈ L²`**, by truncation.
-/

namespace OpenAI086.Manuscript.VonNeumann

open MeasureTheory Finset Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G] [MeasurableConstSMul ℤ G]

/-- The integrand of the kernel-weighted progression form. -/
def Itg (w : G × G → ℂ) (R g b c : G → ℂ) (j i k ℓ : ℤ) (z : G × G) : ℂ :=
  w z * (R (z.1 + j • z.2) * (g (z.1 + i • z.2) * b (z.1 + k • z.2) * c (z.1 + ℓ • z.2)))

/-- The kernel-weighted progression form. -/
def Lam (μ : Measure G) (w : G × G → ℂ) (R g b c : G → ℂ) (j i k ℓ : ℤ) : ℂ :=
  ∫ z, Itg w R g b c j i k ℓ z ∂(μ.prod μ)

theorem slot_measurable (n : ℤ) : Measurable fun z : G × G => z.1 + n • z.2 :=
  measurable_fst.add (measurable_snd.const_smul n)

theorem Itg_measurable {w : G × G → ℂ} {R g b c : G → ℂ} (hw : Measurable w)
    (hR : Measurable R) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
    (j i k ℓ : ℤ) : Measurable (Itg w R g b c j i k ℓ) :=
  hw.mul ((hR.comp (slot_measurable j)).mul
    (((hg.comp (slot_measurable i)).mul (hb.comp (slot_measurable k))).mul
      (hc.comp (slot_measurable ℓ))))

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- Two slots: `∫∫ |R(x+jt)| |g(x+it)| ≤ ‖R‖₂ ‖g‖₂`. -/
theorem lint_two {R g : G → ℂ} (hR : Measurable R) (hg : Measurable g) (j i : ℤ) :
    ∫⁻ z : G × G, ‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ ∂(μ.prod μ) ≤
      eLpNorm R 2 μ * eLpNorm g 2 μ := by
  have hv : ∀ {f : G → ℂ}, Measurable f → ∀ n : ℤ,
      ∫⁻ z : G × G, ‖f (z.1 + n • z.2)‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) = ∫⁻ y, Cube.sq2 f y ∂μ :=
    fun {f} hf n => Telescope.lintegral_vertex μ μ (F := Cube.sq2 f) (Cube.sq2_measurable hf)
      (s := fun t => n • t) (measurable_const_smul n)
  rw [Cube.eLp2 μ hR, Cube.eLp2 μ hg, ← hv hR j, ← hv hg i]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod μ)
    (f := fun z : G × G => ‖R (z.1 + j • z.2)‖ₑ) (g := fun z : G × G => ‖g (z.1 + i • z.2)‖ₑ)
    Real.HolderConjugate.two_two
    (hR.comp (slot_measurable j)).enorm.aemeasurable
    (hg.comp (slot_measurable i)).enorm.aemeasurable

/-- **The crude bound.** -/
theorem Itg_lint {w : G × G → ℂ} {R g b c : G → ℂ} (hR : Measurable R) (hg : Measurable g)
    {W Kb Kc : ℝ≥0∞} (hW : ∀ z, ‖w z‖ₑ ≤ W) (hKb : ∀ y, ‖b y‖ₑ ≤ Kb) (hKc : ∀ y, ‖c y‖ₑ ≤ Kc)
    (j i k ℓ : ℤ) :
    ∫⁻ z, ‖Itg w R g b c j i k ℓ z‖ₑ ∂(μ.prod μ) ≤
      W * Kb * Kc * (eLpNorm R 2 μ * eLpNorm g 2 μ) := by
  have hpt : ∀ z : G × G, ‖Itg w R g b c j i k ℓ z‖ₑ ≤
      W * Kb * Kc * (‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ) := by
    intro z
    unfold Itg
    rw [enorm_mul, enorm_mul, enorm_mul, enorm_mul]
    calc ‖w z‖ₑ * (‖R (z.1 + j • z.2)‖ₑ *
          (‖g (z.1 + i • z.2)‖ₑ * ‖b (z.1 + k • z.2)‖ₑ * ‖c (z.1 + ℓ • z.2)‖ₑ))
        = ‖w z‖ₑ * ‖b (z.1 + k • z.2)‖ₑ * ‖c (z.1 + ℓ • z.2)‖ₑ *
            (‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ) := by ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' (hW z) (hKb _)) (hKc _)) le_rfl
  have hm : Measurable fun z : G × G => ‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ :=
    (hR.comp (slot_measurable j)).enorm.mul (hg.comp (slot_measurable i)).enorm
  calc ∫⁻ z, ‖Itg w R g b c j i k ℓ z‖ₑ ∂(μ.prod μ)
      ≤ ∫⁻ z : G × G, W * Kb * Kc * (‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ)
          ∂(μ.prod μ) := lintegral_mono hpt
    _ = W * Kb * Kc * ∫⁻ z : G × G, ‖R (z.1 + j • z.2)‖ₑ * ‖g (z.1 + i • z.2)‖ₑ ∂(μ.prod μ) :=
        lintegral_const_mul _ hm
    _ ≤ _ := mul_le_mul' le_rfl (lint_two μ hR hg j i)

theorem Lam_crude {w : G × G → ℂ} {R g b c : G → ℂ} (hR : Measurable R) (hg : Measurable g)
    {W Kb Kc : ℝ≥0∞} (hW : ∀ z, ‖w z‖ₑ ≤ W) (hKb : ∀ y, ‖b y‖ₑ ≤ Kb) (hKc : ∀ y, ‖c y‖ₑ ≤ Kc)
    (j i k ℓ : ℤ) :
    ‖Lam μ w R g b c j i k ℓ‖ₑ ≤ W * Kb * Kc * (eLpNorm R 2 μ * eLpNorm g 2 μ) :=
  (enorm_integral_le_lintegral_enorm _).trans (Itg_lint μ hR hg hW hKb hKc j i k ℓ)

theorem Itg_integrable {w : G × G → ℂ} {R g b c : G → ℂ} (hw : Measurable w)
    (hR : Measurable R) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
    {W Kb Kc : ℝ≥0∞} (hW : ∀ z, ‖w z‖ₑ ≤ W) (hKb : ∀ y, ‖b y‖ₑ ≤ Kb) (hKc : ∀ y, ‖c y‖ₑ ≤ Kc)
    (hW' : W < ⊤) (hKb' : Kb < ⊤) (hKc' : Kc < ⊤) (hR2 : eLpNorm R 2 μ < ⊤)
    (hg2 : eLpNorm g 2 μ < ⊤) (j i k ℓ : ℤ) :
    Integrable (Itg w R g b c j i k ℓ) (μ.prod μ) := by
  refine ⟨(Itg_measurable hw hR hg hb hc j i k ℓ).aestronglyMeasurable, ?_⟩
  show ∫⁻ z, ‖Itg w R g b c j i k ℓ z‖ₑ ∂(μ.prod μ) < ⊤
  exact (Itg_lint μ hR hg hW hKb hKc j i k ℓ).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hW' hKb') hKc')
      (ENNReal.mul_lt_top hR2 hg2))

/-! ### The kernel as an absolutely convergent series of characters -/

/-- Characters `χ₁ₘ(x) χ₂ₘ(t)`, each distributed among the four slots. -/
structure Modes (ι : Type*) (G : Type*) [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    [MeasurableNeg G] [MeasurableSub₂ G] [MeasurableConstSMul ℤ G] (j i k ℓ : ℤ) where
  χ₁ : ι → G → ℂ
  χ₂ : ι → G → ℂ
  ψR : ι → G → ℂ
  ψg : ι → G → ℂ
  ψb : ι → G → ℂ
  ψc : ι → G → ℂ
  hχ₁ : ∀ m, IsChar (χ₁ m)
  hχ₂ : ∀ m, IsChar (χ₂ m)
  hψR : ∀ m, IsChar (ψR m)
  hψg : ∀ m, IsChar (ψg m)
  hψb : ∀ m, IsChar (ψb m)
  hψc : ∀ m, IsChar (ψc m)
  mχ₁ : ∀ m, Measurable (χ₁ m)
  mχ₂ : ∀ m, Measurable (χ₂ m)
  mψR : ∀ m, Measurable (ψR m)
  mψg : ∀ m, Measurable (ψg m)
  mψb : ∀ m, Measurable (ψb m)
  mψc : ∀ m, Measurable (ψc m)
  hphase : ∀ m x t, ψR m (x + j • t) * ψg m (x + i • t) * ψb m (x + k • t) *
    ψc m (x + ℓ • t) = χ₁ m x * χ₂ m t

theorem IsChar.enorm_eq {χ : G → ℂ} (hχ : IsChar χ) (x : G) : ‖χ x‖ₑ = 1 := by
  rw [← ofReal_norm, hχ.2 x, ENNReal.ofReal_one]

variable {ι : Type*} {j i k ℓ : ℤ}

/-- One term of the kernel. -/
def kterm (Q : Modes ι G j i k ℓ) (a : ι → ℂ) (m : ι) (z : G × G) : ℂ :=
  a m * (Q.χ₁ m z.1 * Q.χ₂ m z.2)

theorem kterm_enorm (Q : Modes ι G j i k ℓ) (a : ι → ℂ) (m : ι) (z : G × G) :
    ‖kterm Q a m z‖ₑ = ‖a m‖ₑ := by
  unfold kterm
  rw [enorm_mul, enorm_mul, (Q.hχ₁ m).enorm_eq, (Q.hχ₂ m).enorm_eq, one_mul, mul_one]

theorem kterm_norm (Q : Modes ι G j i k ℓ) (a : ι → ℂ) (m : ι) (z : G × G) :
    ‖kterm Q a m z‖ = ‖a m‖ := by
  unfold kterm
  rw [norm_mul, norm_mul, (Q.hχ₁ m).2, (Q.hχ₂ m).2, one_mul, mul_one]

theorem kterm_measurable (Q : Modes ι G j i k ℓ) (a : ι → ℂ) (m : ι) :
    Measurable (kterm Q a m) :=
  measurable_const.mul (((Q.mχ₁ m).comp measurable_fst).mul ((Q.mχ₂ m).comp measurable_snd))

variable (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
include hsc

/-- **Lemma 4.11, first bound, for an absolutely convergent kernel**, bounded `R, g`. -/
theorem Lam_series (Q : Modes ι G j i k ℓ) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ ℓ)
    (a : ι → ℂ) (ha : Summable fun m => ‖a m‖) {w : G × G → ℂ} (hw : Measurable w)
    (hwa : ∀ z, w z = ∑' m, kterm Q a m z) {R g b c : G → ℂ}
    (hR : Measurable R) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
    {MR Mg Mb Mc : ℝ} (hMR : 0 ≤ MR) (hMg : 0 < Mg) (hMb : 0 < Mb) (hMc : 0 < Mc)
    (hR1 : ∀ y, ‖R y‖ ≤ MR) (hg1 : ∀ y, ‖g y‖ ≤ Mg) (hb1 : ∀ y, ‖b y‖ ≤ Mb)
    (hc1 : ∀ y, ‖c y‖ ≤ Mc) (hR2 : eLpNorm R 2 μ < ⊤) (hg2 : eLpNorm g 2 μ < ⊤) :
    ‖Lam μ w R g b c j i k ℓ‖ₑ ≤ (∑' m, ‖a m‖ₑ) *
      (eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc) := by
  have hen : ∀ {f : G → ℂ} {M : ℝ}, (∀ y, ‖f y‖ ≤ M) → ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal M :=
    fun {f M} h y => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h y)
  have hafin : ∑' m, ‖a m‖ₑ ≠ ⊤ := by
    have e : ∑' m, ‖a m‖ₑ = ENNReal.ofReal (∑' m, ‖a m‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m => norm_nonneg _) ha]
      exact tsum_congr fun m => (ofReal_norm (a m)).symm
    rw [e]
    exact ENNReal.ofReal_ne_top
  have hsum : ∀ z, Summable fun m => kterm Q a m z := fun z =>
    Summable.of_norm (ha.congr fun m => (kterm_norm Q a m z).symm)
  set wS : Finset ι → G × G → ℂ := fun S z => ∑ m ∈ S, kterm Q a m z with hwS
  have hwSm : ∀ S, Measurable (wS S) := fun S =>
    Finset.measurable_fun_sum S fun m _ => kterm_measurable Q a m
  -- the tail of the kernel
  have htail : ∀ S z, ‖w z - wS S z‖ₑ ≤ ∑' m : {m // m ∉ S}, ‖a m‖ₑ := by
    intro S z
    have hsplit := (hsum z).sum_add_tsum_subtype_compl S
    have e : w z - wS S z = ∑' m : {m // m ∉ S}, kterm Q a m z := by
      rw [hwa z, ← hsplit]
      show (∑ m ∈ S, kterm Q a m z) + _ - ∑ m ∈ S, kterm Q a m z = _
      ring
    rw [e]
    refine enorm_tsum_le_tsum_enorm.trans (le_of_eq ?_)
    exact tsum_congr fun m => kterm_enorm Q a m z
  have hSbd : ∀ S z, ‖wS S z‖ₑ ≤ ∑' m, ‖a m‖ₑ := by
    intro S z
    calc ‖wS S z‖ₑ ≤ ∑ m ∈ S, ‖kterm Q a m z‖ₑ := enorm_sum_le _ _
      _ = ∑ m ∈ S, ‖a m‖ₑ := Finset.sum_congr rfl fun m _ => kterm_enorm Q a m z
      _ ≤ ∑' m, ‖a m‖ₑ := ENNReal.sum_le_tsum S
  have htailfin : ∀ S : Finset ι, ∑' m : {m // m ∉ S}, ‖a m‖ₑ < ⊤ := fun S =>
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun m => ‖a m‖ₑ).trans_lt
      (lt_top_iff_ne_top.2 hafin)
  set K : ℝ≥0∞ := eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc
    with hK
  set E : ℝ≥0∞ := ENNReal.ofReal Mb * ENNReal.ofReal Mc * (eLpNorm R 2 μ * eLpNorm g 2 μ)
    with hE
  have hEfin : E ≠ ⊤ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top hR2 hg2)).ne
  -- the bound at each finite stage
  have hstage : ∀ S : Finset ι, ‖Lam μ w R g b c j i k ℓ‖ₑ ≤
      (∑' m, ‖a m‖ₑ) * K + (∑' m : {m // m ∉ S}, ‖a m‖ₑ) * E := by
    intro S
    have hI1 : Integrable (Itg (wS S) R g b c j i k ℓ) (μ.prod μ) :=
      Itg_integrable μ (hwSm S) hR hg hb hc (hSbd S) (hen hb1) (hen hc1)
        (lt_top_iff_ne_top.2 hafin) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hR2 hg2 j i k ℓ
    have hI2 : Integrable (Itg (fun z => w z - wS S z) R g b c j i k ℓ) (μ.prod μ) :=
      Itg_integrable μ (hw.sub (hwSm S)) hR hg hb hc (htail S) (hen hb1) (hen hc1)
        (htailfin S) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hR2 hg2 j i k ℓ
    have hadd : Lam μ w R g b c j i k ℓ =
        Lam μ (wS S) R g b c j i k ℓ + Lam μ (fun z => w z - wS S z) R g b c j i k ℓ := by
      unfold Lam
      rw [← integral_add hI1 hI2]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [Itg]
      ring
    have hfin : ‖Lam μ (wS S) R g b c j i k ℓ‖ₑ ≤ (∑' m, ‖a m‖ₑ) * K := by
      have e : Lam μ (wS S) R g b c j i k ℓ =
          ∫ x, ∫ t, (∑ m ∈ S, a m * (Q.χ₁ m x * Q.χ₂ m t)) *
            (R (x + j • t) * (g (x + i • t) * b (x + k • t) * c (x + ℓ • t))) ∂μ ∂μ :=
        integral_prod _ hI1
      rw [e]
      exact (kernel_bound μ hsc S a R g b c hR hg hb hc hMR hMg hMb hMc hR1 hg1 hb1 hc1
        hij hik hil Q.χ₁ Q.χ₂ Q.ψR Q.ψg Q.ψb Q.ψc Q.hχ₁ Q.hχ₂ Q.mχ₁ Q.mχ₂ Q.hψR Q.hψg Q.hψb
        Q.hψc Q.mψR Q.mψg Q.mψb Q.mψc Q.hphase).trans
        (mul_le_mul' (ENNReal.sum_le_tsum S) le_rfl)
    have hrest : ‖Lam μ (fun z => w z - wS S z) R g b c j i k ℓ‖ₑ ≤
        (∑' m : {m // m ∉ S}, ‖a m‖ₑ) * E := by
      refine (Lam_crude μ hR hg (htail S) (hen hb1) (hen hc1) j i k ℓ).trans (le_of_eq ?_)
      rw [hE]
      ring
    rw [hadd]
    exact (enorm_add_le _ _).trans (add_le_add hfin hrest)
  have hlim : Tendsto (fun S : Finset ι =>
      (∑' m, ‖a m‖ₑ) * K + (∑' m : {m // m ∉ S}, ‖a m‖ₑ) * E) atTop
      (𝓝 ((∑' m, ‖a m‖ₑ) * K)) := by
    have h1 := ENNReal.Tendsto.mul_const (b := E)
      (ENNReal.tendsto_tsum_compl_atTop_zero hafin) (Or.inr hEfin)
    have h2 := (tendsto_const_nhds (x := (∑' m, ‖a m‖ₑ) * K)).add h1
    rw [zero_mul, add_zero] at h2
    exact h2
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hstage

variable [μ.IsNegInvariant]

/-- **Lemma 4.11, first bound (group form), for all `R, g ∈ L²`.** -/
theorem Lam_L2 (Q : Modes ι G j i k ℓ) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ ℓ)
    (a : ι → ℂ) (ha : Summable fun m => ‖a m‖) {w : G × G → ℂ} (hw : Measurable w)
    (hwa : ∀ z, w z = ∑' m, kterm Q a m z) {R g b c : G → ℂ}
    (hR : Measurable R) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
    {Mb Mc : ℝ} (hMb : 0 < Mb) (hMc : 0 < Mc) (hb1 : ∀ y, ‖b y‖ ≤ Mb)
    (hc1 : ∀ y, ‖c y‖ ≤ Mc) (hR2 : eLpNorm R 2 μ < ⊤) (hg2 : eLpNorm g 2 μ < ⊤) :
    ‖Lam μ w R g b c j i k ℓ‖ₑ ≤ (∑' m, ‖a m‖ₑ) *
      (eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc) := by
  have hen : ∀ {f : G → ℂ} {M : ℝ}, (∀ y, ‖f y‖ ≤ M) → ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal M :=
    fun {f M} h y => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h y)
  have hafin : ∑' m, ‖a m‖ₑ ≠ ⊤ := by
    have e : ∑' m, ‖a m‖ₑ = ENNReal.ofReal (∑' m, ‖a m‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m => norm_nonneg _) ha]
      exact tsum_congr fun m => (ofReal_norm (a m)).symm
    rw [e]
    exact ENNReal.ofReal_ne_top
  have hW : ∀ z, ‖w z‖ₑ ≤ ∑' m, ‖a m‖ₑ := fun z => by
    rw [hwa z]
    exact enorm_tsum_le_tsum_enorm.trans
      (le_of_eq (tsum_congr fun m => kterm_enorm Q a m z))
  set S : ℝ≥0∞ := ∑' m, ‖a m‖ₑ with hS
  set H : ℝ≥0∞ := S * ENNReal.ofReal Mb * ENNReal.ofReal Mc with hH
  have hHfin : H ≠ ⊤ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hafin)
    ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top).ne
  set r : ℝ≥0∞ := eLpNorm R 2 μ with hr
  set γ : ℝ≥0∞ := eLpNorm g 2 μ with hγ
  have hRn : ∀ n : ℕ, eLpNorm (Cube.trunc n R) 2 μ ≤ r := fun n => Cube.eLpNorm_trunc_le μ hR n
  have hgn : ∀ n : ℕ, eLpNorm (Cube.trunc n g) 2 μ ≤ γ := fun n => Cube.eLpNorm_trunc_le μ hg n
  have mRn := fun n : ℕ => Cube.trunc_measurable hR n
  have mgn := fun n : ℕ => Cube.trunc_measurable hg n
  have hint : ∀ {R' g' : G → ℂ}, Measurable R' → Measurable g' → eLpNorm R' 2 μ < ⊤ →
      eLpNorm g' 2 μ < ⊤ → Integrable (Itg w R' g' b c j i k ℓ) (μ.prod μ) :=
    fun {R' g'} h1 h2 h3 h4 => Itg_integrable μ hw h1 h2 hb hc hW (hen hb1) (hen hc1)
      (lt_top_iff_ne_top.2 hafin) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top h3 h4 j i k ℓ
  have hsubR : ∀ n : ℕ, eLpNorm (R - Cube.trunc n R) 2 μ < ⊤ := fun n =>
    (eLpNorm_sub_le one_le_two).trans_lt (ENNReal.add_lt_top.2 ⟨hR2, (hRn n).trans_lt hR2⟩)
  have hsubg : ∀ n : ℕ, eLpNorm (g - Cube.trunc n g) 2 μ < ⊤ := fun n =>
    (eLpNorm_sub_le one_le_two).trans_lt (ENNReal.add_lt_top.2 ⟨hg2, (hgn n).trans_lt hg2⟩)
  have hstage : ∀ n : ℕ, ‖Lam μ w R g b c j i k ℓ‖ₑ ≤
      H * (r * Cube.unorm μ (Cube.trunc n g)) +
        (H * (eLpNorm (R - Cube.trunc n R) 2 μ * γ) +
          H * (r * eLpNorm (g - Cube.trunc n g) 2 μ)) := by
    intro n
    have hI1 := hint (mRn n) (mgn n) ((hRn n).trans_lt hR2) ((hgn n).trans_lt hg2)
    have hI2 := hint (hR.sub (mRn n)) hg (hsubR n) hg2
    have hI3 := hint (mRn n) (hg.sub (mgn n)) ((hRn n).trans_lt hR2) (hsubg n)
    have hadd : Lam μ w R g b c j i k ℓ =
        Lam μ w (Cube.trunc n R) (Cube.trunc n g) b c j i k ℓ +
          (Lam μ w (R - Cube.trunc n R) g b c j i k ℓ +
            Lam μ w (Cube.trunc n R) (g - Cube.trunc n g) b c j i k ℓ) := by
      have hI23 := hI2.add hI3
      calc Lam μ w R g b c j i k ℓ
          = ∫ z, Itg w (Cube.trunc n R) (Cube.trunc n g) b c j i k ℓ z +
              (Itg w (R - Cube.trunc n R) g b c j i k ℓ +
                Itg w (Cube.trunc n R) (g - Cube.trunc n g) b c j i k ℓ) z ∂(μ.prod μ) :=
            integral_congr_ae (ae_of_all _ fun z => by
              simp only [Itg, Pi.add_apply, Pi.sub_apply]
              ring)
        _ = _ + ∫ z, (Itg w (R - Cube.trunc n R) g b c j i k ℓ +
                Itg w (Cube.trunc n R) (g - Cube.trunc n g) b c j i k ℓ) z ∂(μ.prod μ) :=
            integral_add hI1 hI23
        _ = _ := congrArg _ (integral_add hI2 hI3)
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : ‖Lam μ w (Cube.trunc n R) (Cube.trunc n g) b c j i k ℓ‖ₑ ≤
        H * (r * Cube.unorm μ (Cube.trunc n g)) := by
      have h := Lam_series μ hsc Q hij hik hil a ha hw hwa (mRn n) (mgn n) hb hc hn0.le hn0 hMb
        hMc (fun y => (Cube.trunc_bound R n y).trans (by linarith))
        (fun y => (Cube.trunc_bound g n y).trans (by linarith)) hb1 hc1
        ((hRn n).trans_lt hR2) ((hgn n).trans_lt hg2)
      refine h.trans ?_
      calc S * (eLpNorm (Cube.trunc n R) 2 μ * Cube.unorm μ (Cube.trunc n g) *
            ENNReal.ofReal Mb * ENNReal.ofReal Mc)
          = H * (eLpNorm (Cube.trunc n R) 2 μ * Cube.unorm μ (Cube.trunc n g)) := by
            rw [hH]
            ring
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hRn n) le_rfl)
    have h2 := Lam_crude μ (hR.sub (mRn n)) hg hW (hen hb1) (hen hc1) j i k ℓ
    have h3 := (Lam_crude μ (mRn n) (hg.sub (mgn n)) hW (hen hb1) (hen hc1) j i k ℓ).trans
      (mul_le_mul' le_rfl (mul_le_mul' (hRn n) le_rfl))
    rw [hadd]
    exact (enorm_add_le _ _).trans (add_le_add h1
      ((enorm_add_le _ _).trans (add_le_add h2 h3)))
  -- let `n → ∞`
  have hgconv : Tendsto (fun n : ℕ => eLpNorm (Cube.trunc n g - g) 2 μ) atTop (𝓝 0) :=
    (Cube.tendsto_trunc μ hg hg2).congr fun n => eLpNorm_sub_comm _ _ _ _
  have hU := Cube.unorm_tendsto μ (F := fun n => Cube.trunc n g) mgn hg hg2 hgn le_rfl hgconv
  have hUfin : Cube.unorm μ g ≠ ⊤ := (Cube.unorm_lt_top μ hg hg2).ne
  have l1 : Tendsto (fun n : ℕ => H * (r * Cube.unorm μ (Cube.trunc n g))) atTop
      (𝓝 (H * (r * Cube.unorm μ g))) :=
    ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hU (Or.inr hR2.ne)) (Or.inr hHfin)
  have l2 : Tendsto (fun n : ℕ => H * (eLpNorm (R - Cube.trunc n R) 2 μ * γ)) atTop
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := H)
      (ENNReal.Tendsto.mul_const (Cube.tendsto_trunc μ hR hR2) (Or.inr hg2.ne)) (Or.inr hHfin)
    rwa [zero_mul, mul_zero] at h
  have l3 : Tendsto (fun n : ℕ => H * (r * eLpNorm (g - Cube.trunc n g) 2 μ)) atTop
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := H)
      (ENNReal.Tendsto.const_mul (a := r) (Cube.tendsto_trunc μ hg hg2) (Or.inr hR2.ne))
      (Or.inr hHfin)
    rwa [mul_zero, mul_zero] at h
  have hlim := l1.add (l2.add l3)
  rw [add_zero, add_zero] at hlim
  refine (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hstage).trans (le_of_eq ?_)
  rw [hH]
  ring

end

end OpenAI086.Manuscript.VonNeumann

#print axioms OpenAI086.Manuscript.VonNeumann.Lam_L2
