import Mathlib

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.FiniteGowersCubePhase
section

/-!
# V6: exact third differences of polynomial phases (Section 4.8)

The degree-two Gowers-cube resonance is a fundamental algebraic feature
of the manuscript's quadratic phases.  These are exact real identities.
They do not prove the U³ seminorm estimate or the quantitative inverse
theorem of Section 4.
-/

namespace OpenAI086

/-- Alternating third additive difference on a 3-dimensional cube. -/
def finiteThirdDifference (f : ℝ → ℝ)
    (x h₁ h₂ h₃ : ℝ) : ℝ :=
  f (x + h₁ + h₂ + h₃) -
  f (x + h₁ + h₂) -
  f (x + h₁ + h₃) -
  f (x + h₂ + h₃) +
  f (x + h₁) + f (x + h₂) + f (x + h₃) - f x

/-- All quadratic phases vanish under the third alternating cube
difference, regardless of the four real coefficients and shifts. -/
theorem finite_quadratic_cube_third_difference_zero
    (lambda beta gamma x h₁ h₂ h₃ : ℝ) :
    finiteThirdDifference (fun y => lambda * y ^ 2 + beta * y + gamma)
      x h₁ h₂ h₃ = 0 := by
  unfold finiteThirdDifference
  ring

/-- Cubic phases do not generally vanish: their third difference is
the exact interaction term `6 h₁ h₂ h₃`. This distinguishes the
quadratic resonance from a generic degree-three modulation. -/
theorem finite_cubic_cube_third_difference
    (x h₁ h₂ h₃ : ℝ) :
    finiteThirdDifference (fun y => y ^ 3) x h₁ h₂ h₃ =
      6 * h₁ * h₂ * h₃ := by
  unfold finiteThirdDifference
  ring

end OpenAI086

end

-- Original module: OpenAI086.PaperChartPhase
section

/-! Lemma 4.4, p.19: phase splitting for actual bilinear forms.
The periodic Fourier expansion and Gevrey estimates are not assumed proven. -/
namespace OpenAI086
section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Symmetric chart phase with w = u - n. -/
theorem v25_symmetric_chart_phase (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (u n : E) :
    B u (u-n) = (B u u + B (u-n) (u-n) - B n n)/2 := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [hs n u]
  ring

/-- Isotropy removes the fast-fast skew term exactly. -/
theorem v25_skew_chart_phase (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (uf us nf ns : E) (hff : B uf uf = 0) (hfn : B uf nf = 0) :
    B (uf+us) ((uf+us)-(nf+ns)) =
      B uf us - B uf ns + B us ((uf+us)-(nf+ns)) := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hff, hfn]
  ring

end

/-- A finite shell aggregation step, preserving absolute coefficient mass. -/
theorem v25_shell_pool {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℂ) :
    ∑ k, ‖∑ i, a i k‖ ≤ ∑ i, ∑ k, ‖a i k‖ := by
  calc
    _ ≤ ∑ k, ∑ i, ‖a i k‖ := by
      apply Finset.sum_le_sum
      intro k _
      exact norm_sum_le _ _
    _ = _ := Finset.sum_comm

end OpenAI086

end

-- Original module: OpenAI086.PaperSingleScaleModulation
section

/-! Lemma 4.6 (pp.21–22): exact separation of the linear modulation,
and multiplier estimate in a Hilbert Fourier model. The continuous
Plancherel realization and chart tail estimates remain open. -/
namespace OpenAI086

theorem v26_progression_modulation_phase (a b γ ya yb : ℝ) (hab : a ≠ b) :
    γ*((yb-ya)/(b-a)) = (-γ/(b-a))*ya+(γ/(b-a))*yb := by
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp
  <;> ring

theorem v26_progression_modulation (a b γ ya yb : ℝ) (hab : a ≠ b) :
    Complex.exp (Complex.I * (↑(γ*((yb-ya)/(b-a))) : ℂ)) =
      Complex.exp (Complex.I * (↑((-γ/(b-a))*ya) : ℂ)) *
      Complex.exp (Complex.I * (↑((γ/(b-a))*yb) : ℂ)) := by
  rw [v26_progression_modulation_phase a b γ ya yb hab]
  push_cast
  rw [mul_add, Complex.exp_add]

/-- The Fourier multiplier estimate is independent of the index count.
The actual continuous Fourier transform must still supply Plancherel. -/
theorem v26_multiplier_energy {I : Type*} (s : Finset I)
    (m f : I → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hm : ∀ i ∈ s, ‖m i‖ ≤ A) :
    ∑ i ∈ s, ‖m i*f i‖^2 ≤ A^2*(∑ i ∈ s, ‖f i‖^2) := by
  calc
    _ ≤ ∑ i ∈ s, A^2*‖f i‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hm i hi) 2) (sq_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end OpenAI086

end

-- Original module: OpenAI086.PaperTagMixedCurvature
section

/-! Lemma 6.1, p.40: the opposite mixed curvature coefficients and the
persistence of a bounded-scale Weyl witness under halving. -/
namespace OpenAI086

def v27SlotWeight (i : Fin 4) : ℚ := ![-1,3,-3,1] i

theorem v27_mixed_curvature (i j a b : Fin 4)
    (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b)
    (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) :
    let xi := fun l : Fin 4 => ((b.val : ℚ)-(l.val : ℚ))/((b.val : ℚ)-(a.val : ℚ))
    let ze := fun l : Fin 4 => ((l.val : ℚ)-(a.val : ℚ))/((b.val : ℚ)-(a.val : ℚ))
    v27SlotWeight i*xi i*ze i = -(v27SlotWeight j*xi j*ze j) ∧
      v27SlotWeight i*xi i*ze i ≠ 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp_all [v27SlotWeight] <;> norm_num

/-- The same rational fast-space witness works at the next dyadic scale:
slow horizontal data scale by 1/2 and effective curvature by 1/4. -/
theorem v27_halving_witness (V Q H : ℝ) (hH : 0 ≤ H)
    (hV : |V| ≤ H) (hQ : |Q| ≤ H) : |V/2| ≤ H ∧ |Q/4| ≤ H := by
  rw [abs_div, abs_div]
  norm_num
  constructor <;> linarith

end OpenAI086

end

-- Original module: OpenAI086.QuadraticChartsElementary
section

/-!
# OpenAI #086, Definition 4.1 / Lemma 4.2: d=0 polynomial chart calculus

Proved independently for the ordinary real quadratic phase (the d=0 case
of the paper's chart atoms). The full higher-dimensional rational chart
with Gevrey bounds is NOT modeled here.
-/

namespace OpenAI086

/-- The polynomial phase of a zero-dimensional quadratic chart. -/
def ordinaryQuadratic (lam β γ y : ℝ) : ℝ := lam * y ^ 2 + β * y + γ

/-- Translation acts by an explicit change of quadratic coefficients. -/
theorem ordinaryQuadratic_translate (lam β γ a y : ℝ) :
    ordinaryQuadratic lam β γ (y + a) =
      ordinaryQuadratic lam (β + 2 * lam * a)
        (γ + β * a + lam * a ^ 2) y := by
  unfold ordinaryQuadratic
  ring

/-- Affine change of variables preserves the quadratic chart class. -/
theorem ordinaryQuadratic_affine (lam β γ a b y : ℝ) :
    ordinaryQuadratic lam β γ (a * y + b) =
      ordinaryQuadratic (lam * a ^ 2) (2 * lam * a * b + β * a)
        (lam * b ^ 2 + β * b + γ) y := by
  unfold ordinaryQuadratic
  ring

/-- The product of two zero-dimensional phase factors is obtained by
adding their polynomial phase parameters. -/
theorem ordinaryQuadratic_add (lam₁ β₁ γ₁ lam₂ β₂ γ₂ y : ℝ) :
    ordinaryQuadratic lam₁ β₁ γ₁ y + ordinaryQuadratic lam₂ β₂ γ₂ y =
      ordinaryQuadratic (lam₁ + lam₂) (β₁ + β₂) (γ₁ + γ₂) y := by
  unfold ordinaryQuadratic
  ring

/-- Complex exponentials of quadratic phases multiply exactly. -/
theorem ordinaryQuadratic_exp_mul
    (lam₁ β₁ γ₁ lam₂ β₂ γ₂ y : ℝ) :
    Complex.exp (Complex.I * (ordinaryQuadratic lam₁ β₁ γ₁ y : ℂ)) *
      Complex.exp (Complex.I * (ordinaryQuadratic lam₂ β₂ γ₂ y : ℂ)) =
    Complex.exp (Complex.I *
      (ordinaryQuadratic (lam₁ + lam₂) (β₁ + β₂) (γ₁ + γ₂) y : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  rw [← mul_add]
  congr 1
  exact_mod_cast ordinaryQuadratic_add lam₁ β₁ γ₁ lam₂ β₂ γ₂ y

end OpenAI086

end
