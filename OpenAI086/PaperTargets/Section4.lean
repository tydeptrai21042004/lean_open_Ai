import OpenAI086.PaperTargets.Models
import OpenAI086.PaperProofs.PaperProgressionSeparationAlgebra
import OpenAI086.PaperProofs.PaperInverseDerivative
import OpenAI086.PaperProofs.PaperInverseExtremal
import OpenAI086.PaperProofs.PaperCubeChangesOfVariables

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.PaperTargets.Result_4_3
section

/-!
# Lemma 4.3 — paper page 16

Source opening: Lemma 4.3 (Scale-wise Weyl alternative). Let ϑ be supported in a fixed box in Rk, with supremum norm and Lipschitz norm at most H. Suppose 0 < δ < 1/2 and

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite frequency-correlation model; missing quadratic-chart and inverse estimates.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 4.3.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_4_3_model_goal
    {n : ℕ} (a : Fin n → ℝ) (lambda beta delta : ℝ) : Prop :=
  finiteDetectionTarget a lambda beta delta

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_4_4
section

/-!
# Lemma 4.4 — paper page 18

Source opening: Lemma 4.4 (Chart expansion and uniform tails). Suppose a rational orthogonal splitting satisfies (2), with heights and the indicated sizes at most B. On a fixed box in Rk there is an exact absolutely

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite absolute-tail budget; missing Gevrey/Fourier decay.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 4.4.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_4_4_model_goal
    {n : ℕ} (errors : Fin n → ℝ) (budget : ℝ) : Prop :=
  finiteAbsoluteBudget errors budget

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_4_5
section

/-!
# Lemma 4.5 — paper page 20

Source opening: Lemma 4.5 (Progression separation). Let φi, φk be bounded atoms of complexity at most H in two distinct slots i, k, and let a, b denote the remaining slots. Their product has an exact absolutely

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite 4-input form bound; missing the multilinear singular-integral estimate.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 4.5.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_4_5_model_goal
    {n : ℕ} (kernel : Fin n → ℝ)
    (arguments : Fin 4 → Fin n → ℝ) (budget : ℝ) : Prop :=
  finiteFourLinearTarget kernel arguments budget

end OpenAI086.PaperTargets

-- V18: source-related proof component, not a full paper proof.
#check OpenAI086.v18_progression_pure_quadratic

end

-- Original module: OpenAI086.PaperTargets.Result_4_6
section

/-!
# Lemma 4.6 — paper page 21

Source opening: Lemma 4.6 (Single-scale separation). Fix a term in (4), without its coefficient, of complexity at most H. Let ζ be a fixed nonnegative smooth function, equal to one on the range of t/r allowed by

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite 4-input form bound; missing the multilinear singular-integral estimate.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 4.6.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_4_6_model_goal
    {n : ℕ} (kernel : Fin n → ℝ)
    (arguments : Fin 4 → Fin n → ℝ) (budget : ℝ) : Prop :=
  finiteFourLinearTarget kernel arguments budget

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_4_7
section

/-!
# Theorem 4.7 — paper page 22

Source opening: Theorem 4.7 (Leng–Sah–Sawhney). For a 1-bounded function f : [L] →C with ∥f∥U3[L] ≥δ, there are a degree-two filtered nilmanifold G/Γ, a polynomial sequence g : Z →G adapted to its

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite correlation-to-structured-witness model; missing nilsequence/inverse theorem.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Theorem 4.7.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_4_7_model_goal
    {n : ℕ} (f : Fin n → ℝ)
    (structured : (Fin n → ℝ) → Prop) (delta : ℝ) : Prop :=
  finiteDetectionTarget f 0 0 delta →
    ∃ g : Fin n → ℝ, structured g ∧
      delta ≤ |∑ i : Fin n, f i * g i|

end OpenAI086.PaperTargets

-- Real restricted inverse components, kept separate from the old proxy.
#check OpenAI086.v30_interval_inverse_first_step
#check OpenAI086.v30_extremal_interval_quadratic
#check OpenAI086.v30_extremal_interval_correlation

end

-- Original module: OpenAI086.PaperTargets.Result_4_8
section

/-!
# Lemma 4.8 — paper page 22

Source opening: Lemma 4.8 (Elementary cube bounds). The quantity ∥· ∥U is a seminorm. The mixed cube form with possibly different functions gω at its eight vertices satisfies

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite 8-vertex product model; missing full U³ seminorm and Cauchy–Schwarz–Gowers.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 4.8.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_4_8_model_goal
    (vertices : Fin 8 → ℝ) (M : ℝ) : Prop :=
  |∏ i : Fin 8, vertices i| ≤ M ^ 8

end OpenAI086.PaperTargets

-- V238.14: actual Haar/L2 candidates, not a full paper certification.
#check OpenAI086.v18_cube_high_left_inverse
#check OpenAI086.v23813_mixed_L2
#check OpenAI086.v23813_U_triangle_memLp
#check OpenAI086.v23813_U_sub_le
#check OpenAI086.v23813_mixed_difference
#check OpenAI086.v23814_interval_U
#check OpenAI086.v23814_indicator_positive

end

-- Original module: OpenAI086.PaperTargets.Result_4_9
section

/-!
# Lemma 4.9 — paper page 23

Source opening: Lemma 4.9 (Continuous bounded inverse). For 0 < δ < 1/2, let g be supported on an interval I, with ∥g∥∞≤1 and ∥g∥U(I) ≥δ. There is a bounded atom φ of complexity at most

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite correlation-to-structured-witness model; missing nilsequence/inverse theorem.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 4.9.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_4_9_model_goal
    {n : ℕ} (f : Fin n → ℝ)
    (structured : (Fin n → ℝ) → Prop) (delta : ℝ) : Prop :=
  finiteDetectionTarget f 0 0 delta →
    ∃ g : Fin n → ℝ, structured g ∧
      delta ≤ |∑ i : Fin n, f i * g i|

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_4_10
section

/-!
# Lemma 4.10 — paper page 26

Source opening: Lemma 4.10 (Structured, uniform, and L1 decomposition). For 0 < τ < 1/2 and a function f on I with ∥f∥∞≤1, there is a finite decomposition

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite 3-way splitting identity; missing quantitative structured/uniform control.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 4.10.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_4_10_model_goal
    {n : ℕ} (f : Fin n → ℝ) (tolerance : ℝ) : Prop :=
  ∃ structured uniform err : Fin n → ℝ,
    finiteThreeWayDecomposition f structured uniform err tolerance

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_4_11
section

/-!
# Lemma 4.11 — paper page 27

Source opening: Lemma 4.11 (A generalized von Neumann bound with one L2 input). For four distinct slots occupied by R, g, b, c, one has

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite 4-input form bound; missing the multilinear singular-integral estimate.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 4.11.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_4_11_model_goal
    {n : ℕ} (kernel : Fin n → ℝ)
    (arguments : Fin 4 → Fin n → ℝ) (budget : ℝ) : Prop :=
  finiteFourLinearTarget kernel arguments budget

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_4_12
section

/-!
# Lemma 4.12 — paper page 27

Source opening: Lemma 4.12 (Local detection). Fix q > 2 and C1 ≥1. Suppose that R, h, u, v occupy the four slots in any order and satisfy

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite correlation-to-structured-witness model; missing nilsequence/inverse theorem.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 4.12.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_4_12_model_goal
    {n : ℕ} (f : Fin n → ℝ)
    (structured : (Fin n → ℝ) → Prop) (delta : ℝ) : Prop :=
  finiteDetectionTarget f 0 0 delta →
    ∃ g : Fin n → ℝ, structured g ∧
      delta ≤ |∑ i : Fin n, f i * g i|

end OpenAI086.PaperTargets

end

-- V238.15–16: concrete mesh and perturbation proof candidates.
#check OpenAI086.v23815_grid_int
#check OpenAI086.v23815_grid_nat
#check OpenAI086.v23815_grid_val
#check OpenAI086.v23815_cell_mean_bound
#check OpenAI086.v23815_cell_mean_sub
#check OpenAI086.v23815_cell_mean_const
#check OpenAI086.v23815_cell_sample_error
#check OpenAI086.v23815_integral_partition
#check OpenAI086.v23815_haar_cell_mean
#check OpenAI086.v23815_haar_quadrature
#check OpenAI086.v23816_grid_vertex
#check OpenAI086.v23816_grid_raw
#check OpenAI086.v23816_raw_sample_error
#check OpenAI086.v23816_vertex_displacement
#check OpenAI086.v23816_vertex_sum
#check OpenAI086.v23816_finite_cube_diff
#check OpenAI086.v23816_cell_L1_contract
#check OpenAI086.v23816_ratio_eventual
#check OpenAI086.v23816_replace_inner
#check OpenAI086.v23816_four_replacements
