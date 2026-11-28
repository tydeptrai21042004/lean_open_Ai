import OpenAI086.PaperTargets.Models
import OpenAI086.PaperProofs.PaperCertifiedVariation

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.PaperTargets.Result_7_1
section

/-!
# Lemma 7.1 — paper page 52

Source opening: Lemma 7.1. Let (X, µ) and (W, ν) be finite measure spaces. If 1 < r, s, t < ∞and v ∈Ar(R), then

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite real Bessel row target; missing complex L² projection framework.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 7.1.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_7_1_model_goal
    {n rows : ℕ}
    (B : Fin rows → (Fin n → ℝ) → ℝ) : Prop :=
  finiteRowBesselTarget B

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_7_2
section

/-!
# Lemma 7.2 — paper page 53

Source opening: Lemma 7.2 (Short-block comparison). Let 2 < q < 3. Let T be a finite dyadic tree piece with root R, whose internal summation intervals belong to at most K consecutive depths and to the original

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a uniform finite-scale budget goal; missing scale-independent analytic proof.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 7.2.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_7_2_model_goal
    (scaleContribution : ℕ → ℝ) (budget : ℝ) : Prop :=
  finiteUniformDepthTarget scaleContribution budget

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_7_3
section

/-!
# Lemma 7.3 — paper page 58

Source opening: Lemma 7.3 (Variation on certified endpoint cells). Let ZG,s be a basic coarse output in Equa- tion (14). Consider a common collection of disjoint, or boundedly overlapping, depth intervals [r, t].

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite square-energy target; missing quantitative side-energy proof.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 7.3.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_7_3_model_goal
    {n : ℕ} (outputs : Fin n → ℝ) (budget : ℝ) : Prop :=
  finiteSquareBudget outputs budget

end OpenAI086.PaperTargets

-- Source-related proof candidate, separate from the finite proxy.
#check OpenAI086.v23_certified_variation_split

end

-- Original module: OpenAI086.PaperTargets.Result_7_4
section

/-!
# Lemma 7.4 — paper page 60

Source opening: Lemma 7.4 (Side stacks). Fix a near offset q −p in Equation (15), a transfer step, and a search path. The two time-dependent side inputs can be written, at their uses, as a sum of at most

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite 3-way splitting identity; missing quantitative structured/uniform control.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 7.4.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_7_4_model_goal
    {n : ℕ} (f : Fin n → ℝ) (tolerance : ℝ) : Prop :=
  ∃ structured uniform err : Fin n → ℝ,
    finiteThreeWayDecomposition f structured uniform err tolerance

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_7_5
section

/-!
# Proposition 7.5 — paper page 62

Source opening: Proposition 7.5 (Side estimate). Assume the base and localization hypotheses above, the helper conclusions of Lemma 6.9, and the linear-side square bound (17). Fix p ∈(2/3, 1). After common

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite 4-input form bound; missing the multilinear singular-integral estimate.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Proposition 7.5.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_7_5_model_goal
    {n : ℕ} (kernel : Fin n → ℝ)
    (arguments : Fin 4 → Fin n → ℝ) (budget : ℝ) : Prop :=
  finiteFourLinearTarget kernel arguments budget

end OpenAI086.PaperTargets

end
