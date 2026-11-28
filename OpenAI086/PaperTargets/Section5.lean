import OpenAI086.PaperTargets.Models
import OpenAI086.Finite.FiniteFourSlotIncrementExpansion

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.PaperTargets.Result_5_1
section

/-!
# Lemma 5.1 — paper page 30

Source opening: Lemma 5.1 (A scale sum for one separated term). Suppose the inputs in positions a, b are admissible sequences associated with Fa, Fb, with parameters Dh, L. For m ≥0, let Im consist of

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a uniform finite-scale budget goal; missing scale-independent analytic proof.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 5.1.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_5_1_model_goal
    (scaleContribution : ℕ → ℝ) (budget : ℝ) : Prop :=
  finiteUniformDepthTarget scaleContribution budget

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_5_2
section

/-!
# Corollary 5.2 — paper page 31

Source opening: Corollary 5.2 (A finite predictor list). Fix the two low atoms on J, with complexity at most Hlow. For every B ≥1, their product in the form can be replaced, with absolute length-weighted scale-sum

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite label-count budget; missing full trees and hereditary graph structure.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Corollary 5.2.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_5_2_model_goal
    {n : ℕ} (groups : Fin n → Finset ℕ) (budget : ℕ) : Prop :=
  finiteLabelBudget groups budget

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_5_4
section

/-!
# Lemma 5.4 — paper page 33

Source opening: Lemma 5.4 (Inherited adaptive approximation). Suppose ∥fj∥q,I ≤1 throughout a finite normalized subtree. For every sufficiently large k, one can construct, on segments whose roots have bounded

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite 3-way splitting identity; missing quantitative structured/uniform control.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 5.4.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_5_4_model_goal
    {n : ℕ} (f : Fin n → ℝ) (tolerance : ℝ) : Prop :=
  ∃ structured uniform err : Fin n → ℝ,
    finiteThreeWayDecomposition f structured uniform err tolerance

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_5_5
section

/-!
# Lemma 5.5 — paper page 34

Source opening: Lemma 5.5 (The two-earliest-increments expansion). Take the two earliest increment levels u < t in distinct positions i, j, and let a, b be the complementary positions. Define

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite 4-input form bound; missing the multilinear singular-integral estimate.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 5.5.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_5_5_model_goal
    {n : ℕ} (kernel : Fin n → ℝ)
    (arguments : Fin 4 → Fin n → ℝ) (budget : ℝ) : Prop :=
  finiteFourLinearTarget kernel arguments budget

end OpenAI086.PaperTargets

/- V7: real but strictly weaker source-related proof components. -/
#check OpenAI086.finite_two_slot_increment_expansion
#check OpenAI086.finite_four_slot_first_change_expansion

end

-- Original module: OpenAI086.PaperTargets.Result_5_6
section

/-!
# Proposition 5.6 — paper page 35

Source opening: Proposition 5.6 (Truncating the two high positions). For the tuple above, put k = kt. There are an integer K0 ≤kO(1), further bounded-packing segments, and nested projection families P new

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a uniform finite-scale budget goal; missing scale-independent analytic proof.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Proposition 5.6.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_5_6_model_goal
    (scaleContribution : ℕ → ℝ) (budget : ℝ) : Prop :=
  finiteUniformDepthTarget scaleContribution budget

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_5_7
section

/-!
# Lemma 5.7 — paper page 37

Source opening: Lemma 5.7 (Few active scales for a fixed triple). Fix three bounded basic scalar columns, in three distinct positions, on their common birth subtree. For a dyadic interval I let AI be the norm of

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite label-count budget; missing full trees and hereditary graph structure.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 5.7.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_5_7_model_goal
    {n : ℕ} (groups : Fin n → Finset ℕ) (budget : ℕ) : Prop :=
  finiteLabelBudget groups budget

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_5_8
section

/-!
# Proposition 5.8 — paper page 38

Source opening: Proposition 5.8 (Reduction to the active cell minimum). The remaining patterns, with at least three B arguments and optionally one U argument, can be restricted, with total absolute error at

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a uniform finite-scale budget goal; missing scale-independent analytic proof.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Proposition 5.8.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_5_8_model_goal
    (scaleContribution : ℕ → ℝ) (budget : ℝ) : Prop :=
  finiteUniformDepthTarget scaleContribution budget

end OpenAI086.PaperTargets

end
