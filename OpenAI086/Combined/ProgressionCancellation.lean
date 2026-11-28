import Mathlib

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.FiniteMarginalCancellation
section

/-!
# OpenAI #086, Lemma 2.4: finite-difference marginal cancellation model

The continuous paper constructs W as a product of directional derivatives.
For finitely supported discrete differences along a progression line,
endpoint cancellation is an exact telescoping identity.  This file proves
that discrete analogue, not the continuous Gevrey derivative/integral case.
-/

namespace OpenAI086

/-- The sum of consecutive differences on a finite discrete interval. -/
def discreteMarginal (g : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range N, (g (k + 1) - g k)

/-- Discrete fundamental theorem of calculus (no smoothness needed). -/
theorem discreteMarginal_eq_endpoints (g : ℕ → ℂ) (N : ℕ) :
    discreteMarginal g N = g N - g 0 := by
  induction N with
  | zero => simp [discreteMarginal]
  | succ n ih =>
      simp only [discreteMarginal, Finset.sum_range_succ] at ih ⊢
      rw [ih]
      abel

/-- If both endpoints vanish, the entire discrete marginal vanishes. -/
theorem discreteMarginal_zero (g : ℕ → ℂ) (N : ℕ)
    (h₀ : g 0 = 0) (hN : g N = 0) :
    discreteMarginal g N = 0 := by
  rw [discreteMarginal_eq_endpoints, h₀, hN, sub_self]

/-- One-point progression marginal for any of the four paper slots.
All arithmetic is kept in the actual progression coordinates. -/
def discreteProgressionMarginal
    (F : ℝ → ℝ → ℂ) (j : Fin 4) (u : ℝ) (N : ℕ) : ℂ :=
  discreteMarginal
    (fun n => F (u - (j.val : ℝ) * (n : ℝ)) (n : ℝ)) N

/-- Discrete marginal cancellation along a line of constant `x+j*t`. -/
theorem discreteProgressionMarginal_zero
    (F : ℝ → ℝ → ℂ) (j : Fin 4) (u : ℝ) (N : ℕ)
    (hstart : F u 0 = 0)
    (hend : F (u - (j.val : ℝ) * (N : ℝ)) (N : ℝ) = 0) :
    discreteProgressionMarginal F j u N = 0 := by
  unfold discreteProgressionMarginal
  apply discreteMarginal_zero
  · simpa using hstart
  · exact hend

end OpenAI086

end

-- Original module: OpenAI086.PaperActiveMarginal
section

/-! Lemma 5.7, p.37: cancellation at a tiny t-frequency after removing
the effective quadratic phase. The integration is over an actual real
interval, with the exact zero marginal as input. -/
namespace OpenAI086
open MeasureTheory intervalIntegral

theorem v27_tiny_frequency_marginal (w f : ℝ → ℂ) (a b M ε : ℝ)
    (c : ℂ) (hw : IntervalIntegrable w volume a b)
    (hf : IntervalIntegrable (fun t => w t*f t) volume a b)
    (hzero : (∫ t in a..b, w t) = 0)
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hbound : ∀ t ∈ Set.uIoc a b, ‖w t‖ ≤ M)
    (hsmall : ∀ t ∈ Set.uIoc a b, ‖f t-c‖ ≤ ε) :
    ‖∫ t in a..b, w t*f t‖ ≤ M*ε*|b-a| := by
  have hc : IntervalIntegrable (fun t => w t*c) volume a b := hw.mul_const c
  have hid : (∫ t in a..b, w t*f t) = ∫ t in a..b, w t*(f t-c) := by
    have hfun : (fun t => w t*(f t-c)) = (fun t => w t*f t-w t*c) := by
      funext t; ring
    rw [hfun, integral_sub hf hc, integral_mul_const, hzero, zero_mul, sub_zero]
  rw [hid]
  apply norm_integral_le_of_norm_le_const
  intro t ht
  rw [norm_mul]
  exact mul_le_mul (hbound t ht) (hsmall t ht) (norm_nonneg _) hM

/-- In the pure constant-frequency case the actual marginal is exactly zero. -/
theorem v27_constant_marginal (w : ℝ → ℂ) (a b : ℝ) (c : ℂ)
    (hzero : (∫ t in a..b, w t) = 0) :
    (∫ t in a..b, w t*c) = 0 := by
  rw [integral_mul_const, hzero, zero_mul]

end OpenAI086

end

-- Original module: OpenAI086.ProgressionGeometry
section

/-!
# OpenAI #086, §2: independent geometry of the progression coordinates

The four-coordinate map is `y j = x + j*t`.  These are the exact elementary
algebraic statements needed at the beginning of the local-form argument.
They do NOT establish Lemma 2.1's integral estimate.
-/

namespace OpenAI086

/-- Two distinct progression coordinates determine `(x,t)` algebraically. -/
theorem two_coordinates_inversion (a b x t : ℝ) :
    (b - a) * x = b * (x + a * t) - a * (x + b * t) ∧
    (b - a) * t = (x + b * t) - (x + a * t) := by
  constructor <;> ring

/-- The two-coordinate mapping is injective whenever its slopes differ. -/
theorem two_coordinates_injective
    (a b x t x' t' : ℝ) (hab : a ≠ b)
    (hi : x + a * t = x' + a * t')
    (hj : x + b * t = x' + b * t') :
    x = x' ∧ t = t' := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hprod : (b - a) * (t - t') = 0 := by
    calc
      (b - a) * (t - t') =
          (x + b*t - (x' + b*t')) - (x + a*t - (x' + a*t')) := by ring
      _ = 0 := by rw [hj, hi]; ring
  have ht : t = t' := by
    have hd : t - t' = 0 := (mul_eq_zero.mp hprod).resolve_left hba
    exact sub_eq_zero.mp hd
  constructor
  · rw [ht] at hi
    linarith
  · exact ht

/-- The Jacobian determinant of `(x,t) ↦ (x+a*t,x+b*t)` is `b-a`. -/
theorem progression_jacobian (a b : ℝ) :
    (1 : ℝ) * b - a * 1 = b - a := by ring

/-- The progression at the three shifts in Theorem 1.1. -/
theorem three_shifts (x t : ℝ) :
    (x + 1*t, x + 2*t, x + 3*t) = (x+t, x+2*t, x+3*t) := by simp

end OpenAI086

end
