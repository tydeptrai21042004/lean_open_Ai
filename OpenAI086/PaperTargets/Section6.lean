import OpenAI086.PaperTargets.Models
import OpenAI086.Finite.FinitePathTelescoping
import OpenAI086.Finite.FiniteCatalogClosure
import OpenAI086.PaperProofs.PaperEndpointSeparation
import OpenAI086.Finite.FiniteCatalogQuantitative

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.PaperTargets.Result_6_1
section

/-!
# Lemma 6.1 — paper page 40

Source opening: Lemma 6.1 (Separation of different tags). Fix an upper bound exp(kO(1)) for the complexities of the single columns under consideration. Given τ2 > 0 with log(1/τ2) ≤kO(1), one can choose

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite frequency-correlation model; missing quadratic-chart and inverse estimates.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 6.1.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_6_1_model_goal
    {n : ℕ} (a : Fin n → ℝ) (lambda beta delta : ℝ) : Prop :=
  finiteDetectionTarget a lambda beta delta

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_6_2
section

/-!
# Lemma 6.2 — paper page 41

Source opening: Lemma 6.2 (Endpoint bounds along a short path). Suppose two tags can be joined, at one scale, by a path of length L ≤poly(P, k). Their difference data satisfy (2) in their own endpoint coordinates,

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite absolute-tail budget; missing Gevrey/Fourier decay.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 6.2.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_6_2_model_goal
    {n : ℕ} (errors : Fin n → ℝ) (budget : ℝ) : Prop :=
  finiteAbsoluteBudget errors budget

end OpenAI086.PaperTargets

/- V7: real but strictly weaker source-related proof components. -/
#check OpenAI086.finite_path_endpoint_bound

end

-- Original module: OpenAI086.PaperTargets.Result_6_3
section

/-!
# Lemma 6.3 — paper page 42

Source opening: Lemma 6.3 (Color budget and exceptional roots). For sufficiently large starting k, the preceding construction uses at most L colors, with at most d8

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite exceptional-fraction goal; missing stopping geometry.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 6.3.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_6_3_model_goal
    {n : ℕ} (exceptional : Finset (Fin n)) (rho : ℝ) : Prop :=
  finiteExceptionalBudget exceptional rho

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_6_4
section

/-!
# Lemma 6.4 — paper page 43

Source opening: Lemma 6.4 (Mask inclusion, closure, and separation). The following assertions hold for every allowed pad.

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite label-count budget; missing full trees and hereditary graph structure.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 6.4.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_6_4_model_goal
    {n : ℕ} (groups : Fin n → Finset ℕ) (budget : ℕ) : Prop :=
  finiteLabelBudget groups budget

end OpenAI086.PaperTargets

/- V7: real but strictly weaker source-related proof components. -/
#check OpenAI086.finite_catalog_iterate_in_closed_set

end

-- Original module: OpenAI086.PaperTargets.Result_6_5
section

/-!
# Lemma 6.5 — paper page 45

Source opening: Lemma 6.5 (Bessel separation of usable endpoint spaces). Fix a slot and a color. For each of finitely many groups G let ZG be a finite sum of available main pure columns, with constant

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite real Bessel row target; missing complex L² projection framework.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 6.5.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_6_5_model_goal
    {n rows : ℕ}
    (B : Fin rows → (Fin n → ℝ) → ℝ) : Prop :=
  finiteRowBesselTarget B

end OpenAI086.PaperTargets

#check OpenAI086.v22_endpoint_synthesis

end

-- Original module: OpenAI086.PaperTargets.Result_6_6
section

/-!
# Lemma 6.6 — paper page 46

Source opening: Lemma 6.6 (A uniform same-tag test). For each original vertex v there is a fixed template family in every slot, consisting of bounded pure columns of normalized tag v and unrestricted linear

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite frequency-correlation model; missing quadratic-chart and inverse estimates.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 6.6.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_6_6_model_goal
    {n : ℕ} (a : Fin n → ℝ) (lambda beta delta : ℝ) : Prop :=
  finiteDetectionTarget a lambda beta delta

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_6_7
section

/-!
# Lemma 6.7 — paper page 48

Source opening: Lemma 6.7 (Catalog closure and its budget). The main closure and then the helper closure can be performed at every active cell with path counts satisfying log nmax ≤kO(1). The exponent is fixed

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite label-count budget; missing full trees and hereditary graph structure.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 6.7.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_6_7_model_goal
    {n : ℕ} (groups : Fin n → Finset ℕ) (budget : ℕ) : Prop :=
  finiteLabelBudget groups budget

end OpenAI086.PaperTargets

/- V7: real but strictly weaker source-related proof components. -/
#check OpenAI086.finite_catalog_iterate_card_growth

end

-- Original module: OpenAI086.PaperTargets.Result_6_8
section

/-!
# Proposition 6.8 — paper page 49

Source opening: Proposition 6.8 (Localization into current groups). For an active pattern in (11), there are poly(k) fixed search leaves such that, up to total absolute length-weighted error at most Ce−k|R|,

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite 4-input form bound; missing the multilinear singular-integral estimate.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Proposition 6.8.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_6_8_model_goal
    {n : ℕ} (kernel : Fin n → ℝ)
    (arguments : Fin 4 → Fin n → ℝ) (budget : ℝ) : Prop :=
  finiteFourLinearTarget kernel arguments budget

end OpenAI086.PaperTargets

end

-- Original module: OpenAI086.PaperTargets.Result_6_9
section

/-!
# Lemma 6.9 — paper page 50

Source opening: Lemma 6.9 (Outgoing filters and near-band defects). At a use of (14), suppose slots a, b are fixed side states Sa, Sb, chosen independently of the helper catalog. Suppose the other two slots have

STATUS: TYPED FINITE MODEL ONLY. NOT THE PAPER STATEMENT OR PROOF.
This is a finite 4-input form bound; missing the multilinear singular-integral estimate.
The actual analytic theorem still needs a faithful formulation and proof.
-/

namespace OpenAI086.PaperTargets

/-- Finite-model proof obligation for Lemma 6.9.
    Its hypotheses and conclusion DO NOT certify the full paper result. -/
def result_6_9_model_goal
    {n : ℕ} (kernel : Fin n → ℝ)
    (arguments : Fin 4 → Fin n → ℝ) (budget : ℝ) : Prop :=
  finiteFourLinearTarget kernel arguments budget

end OpenAI086.PaperTargets

end
