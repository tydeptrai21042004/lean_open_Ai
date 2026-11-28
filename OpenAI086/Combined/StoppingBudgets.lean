import Mathlib

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.FiniteClippingBudget
section

/-!
# V6: squared finite clipping budget

The paper's Sections 5, 9 and 10 repeatedly clip a nonnegative local
contribution by a quality threshold before summing and interpolating.
This module proves the square-level elementary estimate, without
claiming the paper's stronger p in (2/3,1) power saving.
-/

namespace OpenAI086

/-- The square of a clipped nonnegative value is at most the product
of the clipping threshold and the original value. -/
theorem finite_clipped_square_le (eta a : ℝ)
    (heta : 0 ≤ eta) (ha : 0 ≤ a) :
    (min eta a) ^ 2 ≤ eta * a := by
  have hnonneg : 0 ≤ min eta a := le_min heta ha
  calc
    (min eta a) ^ 2 = (min eta a) * (min eta a) := by ring
    _ ≤ eta * (min eta a) :=
      mul_le_mul_of_nonneg_right (min_le_left eta a) hnonneg
    _ ≤ eta * a := mul_le_mul_of_nonneg_left (min_le_right eta a) heta

/-- A summed finite clipping budget with *no factor depending on the
number of summands*. The higher-exponent interpolation and geometric
stopping argument are separate, open obligations. -/
theorem finite_clipped_square_sum_bound {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (eta : ℝ) (heta : 0 ≤ eta)
    (ha : ∀ i, 0 ≤ a i) :
    (∑ i : ι, (min eta (a i)) ^ 2) ≤ eta * (∑ i : ι, a i) := by
  classical
  calc
    (∑ i : ι, (min eta (a i)) ^ 2) ≤ ∑ i : ι, eta * a i := by
      apply Finset.sum_le_sum
      intro i _
      exact finite_clipped_square_le eta (a i) heta (ha i)
    _ = eta * (∑ i : ι, a i) := by rw [Finset.mul_sum]

end OpenAI086

end

-- Original module: OpenAI086.FiniteStoppingSets
section

/-!
# OpenAI #086, Lemma 2.4: finite union of four exceptional sets

This proves a genuine finite-set counterpart of the paper's union-of-stops
estimate. The real proof uses measure, dyadic stopping times, and a maximal
function; those analytic elements are not inferred from a cardinality model.
-/

namespace OpenAI086

/-- Four exceptional sets of size at most `|root|/16` have a union of
size at most `|root|/4`, even when they overlap. -/
theorem four_finite_stop_union_bound
    {α : Type*} [DecidableEq α]
    (root S₀ S₁ S₂ S₃ : Finset α)
    (h₀ : 16 * S₀.card ≤ root.card)
    (h₁ : 16 * S₁.card ≤ root.card)
    (h₂ : 16 * S₂.card ≤ root.card)
    (h₃ : 16 * S₃.card ≤ root.card) :
    4 * (S₀ ∪ S₁ ∪ S₂ ∪ S₃).card ≤ root.card := by
  have h01 := Finset.card_union_le S₀ S₁
  have h012 := Finset.card_union_le (S₀ ∪ S₁) S₂
  have h0123 := Finset.card_union_le (S₀ ∪ S₁ ∪ S₂) S₃
  omega

end OpenAI086

end

-- Original module: OpenAI086.FiniteTonelliBudget
section

/-!
# Finite pathwise packing (Section 3.1)

The manuscript passes from a pointwise budget along every spatial path
  `∑_{I∋y} a_I ≤ A`
to a length-weighted sum over cells by Tonelli.

This module proves the corresponding **finite weighted Fubini inequality**
with arbitrary nonnegative point masses. It does not claim the measurable
Tonelli theorem or the dyadic stopping construction from the paper.
The source and proof are independent and use only Mathlib.
-/

namespace OpenAI086

/-- Weighted finite Tonelli: summing a pathwise upper budget over points
bounds the total mass of all cell-point incidences.  This is uniform in
the number of cells and does not require any cell-disjointness. -/
theorem finite_weighted_path_budget
    {Point Cell : Type*} [Fintype Point] [Fintype Cell]
    (w : Point → ℝ) (occupancy : Cell → Point → ℝ) (A : ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hpath : ∀ x, (∑ I : Cell, occupancy I x) ≤ A) :
    (∑ I : Cell, ∑ x : Point, w x * occupancy I x) ≤
      A * (∑ x : Point, w x) := by
  classical
  calc
    (∑ I : Cell, ∑ x : Point, w x * occupancy I x) =
        ∑ x : Point, ∑ I : Cell, w x * occupancy I x := by
          rw [Finset.sum_comm]
    _ = ∑ x : Point, w x * (∑ I : Cell, occupancy I x) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
    _ ≤ ∑ x : Point, w x * A := by
          apply Finset.sum_le_sum
          intro x _
          exact mul_le_mul_of_nonneg_left (hpath x) (hw x)
    _ = A * (∑ x : Point, w x) := by
          rw [← Finset.sum_mul]
          ring

/-- For nonnegative path budgets, the pointwise version also gives an
upper bound for each individual (nonnegative) point-weighted row. -/
theorem finite_single_cell_from_path_budget
    {Point Cell : Type*} [Fintype Point] [Fintype Cell]
    [DecidableEq Cell]
    (w : Point → ℝ) (occupancy : Cell → Point → ℝ) (A : ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hnonneg : ∀ I x, 0 ≤ occupancy I x)
    (hpath : ∀ x, (∑ I : Cell, occupancy I x) ≤ A)
    (J : Cell) :
    (∑ x : Point, w x * occupancy J x) ≤
      A * (∑ x : Point, w x) := by
  have hsingle (x : Point) : occupancy J x ≤ ∑ I : Cell, occupancy I x := by
    exact Finset.single_le_sum (fun I _ hne => hnonneg I x) (Finset.mem_univ J)
  calc
    (∑ x : Point, w x * occupancy J x) ≤
        ∑ x : Point, w x * (∑ I : Cell, occupancy I x) := by
          apply Finset.sum_le_sum
          intro x _
          exact mul_le_mul_of_nonneg_left (hsingle x) (hw x)
    _ ≤ ∑ x : Point, w x * A := by
          apply Finset.sum_le_sum
          intro x _
          exact mul_le_mul_of_nonneg_left (hpath x) (hw x)
    _ = A * (∑ x : Point, w x) := by
          rw [← Finset.sum_mul]
          ring

end OpenAI086

end
