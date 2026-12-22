import OpenAI086.Manuscript.KernelFourier
import OpenAI086.Manuscript.Theorem47
import OpenAI086.Section10_Completion.ActualAbsorptionBridge

/-!
# Theorem 1.1, conditional: what is assumed, in one place

* `Remaining` — the one statement still to be proved: from Theorem 4.7 (`LengSahSawhney`),
  the base expansion of Sections 4–10 (`V219ExpansionInput`) for some admissible constants.
  It is an open obligation, **not** a theorem.
* `theorem_1_1` — `LengSahSawhney → Remaining → V41FullMainGoal`, where `V41FullMainGoal` is
  Theorem 1.1: the `L³ × L³ × L³ → L¹` bound on Schwartz functions and the unique bounded
  trilinear extension.
* `HI_eq_fourLinear`, `admissible_of_V41`, `lemma_4_11_native` — the forms and kernels of the
  `Manuscript` files agree with those of the final reduction, so Lemma 4.11 (first bound) holds
  for the project's own admissible kernels.
-/

namespace OpenAI086.Manuscript

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- **The remaining obligation.** -/
def Remaining : Prop :=
  LengSahSawhney → ∃ q A c θ B K : ℝ, 2 < q ∧ q < 3 ∧ 2 ≤ A ∧ 0 < c ∧ 0 < θ ∧ 0 < B ∧
    V219ExpansionInput (1 / 6) Native.v106RegularConstant q A c θ B K

/-- **Theorem 1.1**, from Theorem 4.7 and the remaining obligation. -/
theorem theorem_1_1 (hLSS : LengSahSawhney) (h : Remaining) : V41FullMainGoal := by
  obtain ⟨q, A, c, θ, B, K, hq, hq3, hA, hc, hθ, hB, hexp⟩ := h hLSS
  exact v220_full_main_of_base_expansion q A c θ B K hq hq3 hA hc hθ hB hexp

/-! ### The local forms and kernels agree -/

theorem HI_eq_fourLinear (r : ℝ) (w : ℝ → ℝ → ℂ) (z : Fin 4 → ℝ → ℂ) :
    LocalForm.HI r w z = fourLinearLocalForm r w z := by
  have e : (((r ^ 2)⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ ^ 2 := by
    rw [Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
  unfold LocalForm.HI fourLinearLocalForm
  rw [e]
  rfl

theorem iter_two (f : ℝ → ℂ) : iteratedDeriv 2 f = deriv (deriv f) := by
  show iteratedDeriv (0 + 1 + 1) f = deriv (deriv f)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]

theorem Dxx_eq {W : ℝ × ℝ → ℂ} (hW : ContDiff ℝ (2 : ℕ) W) (x t : ℝ) :
    VonNeumann.Dxx W (x, t) = iteratedDeriv 2 (fun u => W (u, t)) x := by
  have h1 : Differentiable ℝ W := hW.differentiable (by norm_num)
  have h2 : Differentiable ℝ (VonNeumann.dir (1, 0) W) :=
    (VonNeumann.dir_smooth (k := 1) hW (1, 0)).differentiable (by norm_num)
  have e1 : deriv (fun u => W (u, t)) = fun u => VonNeumann.dir (1, 0) W (u, t) :=
    funext fun u => (VonNeumann.deriv_x h1 u t).deriv
  rw [iter_two, e1]
  exact (VonNeumann.deriv_x h2 x t).deriv.symm

theorem Dtt_eq {W : ℝ × ℝ → ℂ} (hW : ContDiff ℝ (2 : ℕ) W) (x t : ℝ) :
    VonNeumann.Dtt W (x, t) = iteratedDeriv 2 (fun s => W (x, s)) t := by
  have h1 : Differentiable ℝ W := hW.differentiable (by norm_num)
  have h2 : Differentiable ℝ (VonNeumann.dir (0, 1) W) :=
    (VonNeumann.dir_smooth (k := 1) hW (0, 1)).differentiable (by norm_num)
  have e1 : deriv (fun s => W (x, s)) = fun s => VonNeumann.dir (0, 1) W (x, s) :=
    funext fun s => (VonNeumann.deriv_t h1 x s).deriv
  rw [iter_two, e1]
  exact (VonNeumann.deriv_t h2 x t).deriv.symm

/-- `(C₀(n+2))^{C₀(n+2)}` is increasing in `n`; the value at `n = 4` bounds the ones used. -/
def kernelBound (C0 : ℝ) : ℝ := (C0 * 6) ^ (C0 * 6)

theorem kernelBound_mono {C0 s : ℝ} (hC : 1 ≤ C0) (h2 : 2 ≤ s) (h6 : s ≤ 6) :
    (C0 * s) ^ (C0 * s) ≤ kernelBound C0 := by
  have h1 : 1 ≤ C0 * s := by nlinarith
  have hle : C0 * s ≤ C0 * 6 := mul_le_mul_of_nonneg_left h6 (by linarith)
  exact (Real.rpow_le_rpow (by linarith) hle (by linarith)).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hle)

/-- **An admissible kernel of the final reduction satisfies the hypotheses of Lemma 4.11.** -/
theorem admissible_of_V41 {L : V41Lattice} {I : V41Cell} {c0 C0 : ℝ} (hc0 : 0 < c0)
    (hC : 1 ≤ C0) {w : ℝ → ℝ → ℂ} (h : V41Admissible L I c0 C0 w) :
    VonNeumann.Admissible (v41Left L I) (L.scale I.1) (kernelBound C0) w := by
  obtain ⟨hs, hsupp, -, hder⟩ := h
  set r := L.scale I.1 with hr
  have hr0 : 0 < r := L.scale_pos I.1
  have hW4 : ContDiff ℝ (4 : ℕ) fun p : ℝ × ℝ => w p.1 p.2 := hs 4
  have hW2 : ContDiff ℝ (2 : ℕ) fun p : ℝ × ℝ => w p.1 p.2 := hs 2
  have hWxx : ContDiff ℝ (2 : ℕ) (VonNeumann.Dxx fun p : ℝ × ℝ => w p.1 p.2) :=
    VonNeumann.dir_smooth (k := 2) (VonNeumann.dir_smooth (k := 3) hW4 (1, 0)) (1, 0)
  -- `r^n |∂ⁿ w| ≤ D` from condition (3)
  have scale : ∀ (n : ℕ) {y D : ℝ}, y ≤ r⁻¹ ^ n * D → r ^ n * y ≤ D := by
    intro n y D hy
    calc r ^ n * y ≤ r ^ n * (r⁻¹ ^ n * D) := mul_le_mul_of_nonneg_left hy (pow_nonneg hr0.le n)
      _ = D := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow, one_mul]
  have bd : ∀ (a b : ℕ) (x t : ℝ), a + b ≤ 4 →
      r ^ (a + b) * ‖v41Partial a b w x t‖ ≤ kernelBound C0 := by
    intro a b x t hab
    have hcast : (a : ℝ) + (b : ℝ) ≤ 4 := by exact_mod_cast hab
    have h0 : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by positivity
    exact (scale (a + b) (hder a b x t)).trans
      (kernelBound_mono hC (by linarith) (by linarith))
  refine ⟨by exact_mod_cast hW4, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t hne j
    obtain ⟨h1, h2⟩ := hsupp x t hne j
    have hm : 0 < c0 * r := mul_pos hc0 hr0
    unfold progressionCoordinate at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨x, t⟩
    have h1 := bd 0 0 x t (by norm_num)
    have e : v41Partial 0 0 w x t = w x t := by
      unfold v41Partial
      simp only [iteratedDeriv_zero]
    rw [e] at h1
    simpa using h1
  · rintro ⟨x, t⟩
    have h1 := bd 2 0 x t (by norm_num)
    have e : v41Partial 2 0 w x t = VonNeumann.Dxx (fun p : ℝ × ℝ => w p.1 p.2) (x, t) := by
      unfold v41Partial
      rw [iteratedDeriv_zero, Dxx_eq hW2]
    rw [e] at h1
    exact h1
  · rintro ⟨x, t⟩
    have h1 := bd 0 2 x t (by norm_num)
    have e : v41Partial 0 2 w x t = VonNeumann.Dtt (fun p : ℝ × ℝ => w p.1 p.2) (x, t) := by
      unfold v41Partial
      simp only [iteratedDeriv_zero]
      rw [Dtt_eq hW2]
    rw [e] at h1
    exact h1
  · rintro ⟨x, t⟩
    have h1 := bd 2 2 x t (by norm_num)
    have e : v41Partial 2 2 w x t =
        VonNeumann.Dtt (VonNeumann.Dxx fun p : ℝ × ℝ => w p.1 p.2) (x, t) := by
      rw [Dtt_eq hWxx]
      unfold v41Partial
      congr 1
      funext s
      exact (Dxx_eq hW2 x s).symm
    rw [e] at h1
    exact h1

/-- **Lemma 4.11, first bound, for the project's own forms and admissible kernels.** -/
theorem lemma_4_11_native [Fact ((0 : ℝ) < 16)]
    [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
    [MeasurableSub₂ (AddCircle (16 : ℝ))] [MeasurableConstSMul ℤ (AddCircle (16 : ℝ))]
    [(AddCircle.haarAddCircle (T := (16 : ℝ))).IsNegInvariant]
    {L : V41Lattice} {I : V41Cell} {c0 C0 : ℝ} (hc0 : 0 < c0) (hC : 1 ≤ C0)
    {w : ℝ → ℝ → ℂ} (hw : V41Admissible L I c0 C0 w)
    (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → ℝ → ℂ) (hz : ∀ j, Measurable (z j))
    (hR0 : ∀ x, x ∉ v41Interval L I → z (σ 0) x = 0)
    (hg0 : ∀ x, x ∉ v41Interval L I → z (σ 1) x = 0)
    (hR2 : eLpNorm (VonNeumann.nrm (v41Left L I) (L.scale I.1) (z (σ 0))) 2
      (volume.restrict (Ico 0 1)) < ⊤)
    (hg2 : eLpNorm (VonNeumann.nrm (v41Left L I) (L.scale I.1) (z (σ 1))) 2
      (volume.restrict (Ico 0 1)) < ⊤)
    {Mb Mc : ℝ} (hMb : 0 < Mb) (hMc : 0 < Mc) (hb1 : ∀ y, ‖z (σ 2) y‖ ≤ Mb)
    (hc1 : ∀ y, ‖z (σ 3) y‖ ≤ Mc) :
    ‖fourLinearLocalForm (L.scale I.1) w z‖ₑ ≤
      256 * (ENNReal.ofReal (VonNeumann.Cq ^ 2 * kernelBound C0) *
        (eLpNorm (VonNeumann.nrm (v41Left L I) (L.scale I.1) (z (σ 0))) 2
            (volume.restrict (Ico 0 1)) *
          Cube.unorm AddCircle.haarAddCircle
            (Cube.ext16 (VonNeumann.nrm (v41Left L I) (L.scale I.1) (z (σ 1)))) *
          ENNReal.ofReal Mb * ENNReal.ofReal Mc)) := by
  rw [← HI_eq_fourLinear]
  exact VonNeumann.lemma_4_11_first (L.scale_pos I.1) (admissible_of_V41 hc0 hC hw) σ z hz
    hR0 hg0 hR2 hg2 hMb hMc hb1 hc1

end

end OpenAI086.Manuscript

#print axioms OpenAI086.Manuscript.theorem_1_1
#print axioms OpenAI086.Manuscript.lemma_4_11_native
