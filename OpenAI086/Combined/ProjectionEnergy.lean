import Mathlib

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.FiniteCompression
section

/-!
# OpenAI #086, §3.4: fixed-anchor special case of row compression

The main Lemma 3.4 allows the projection product to DEPEND ON THE CELL u(ν)
and controls this dependence uniformly in depth using a private-coordinate
budget. Here we verify the basic common-anchor (cell-independent) step.
This is an actual implication in arbitrary normed spaces, not a proof of
full Lemma 3.4.
-/

namespace OpenAI086

/-- A contraction applied *before the same Bessel row* retains the row
square bound. The result is valid without any commutativity assumptions. -/
theorem fixed_anchor_row_contraction
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (B : ι → E → F) (T : E → E)
    (hB : ∀ z, (∑ i : ι, ‖B i z‖ ^ 2) ≤ ‖z‖ ^ 2)
    (hT : ∀ z, ‖T z‖ ≤ ‖z‖)
    (z : E) :
    (∑ i : ι, ‖B i (T z)‖ ^ 2) ≤ ‖z‖ ^ 2 := by
  have hh := hB (T z)
  have hle := hT z
  have hnonneg : 0 ≤ ‖T z‖ := norm_nonneg _
  have hnonneg2 : 0 ≤ ‖z‖ := norm_nonneg _
  have hsquares : ‖T z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hnonneg hnonneg2)]
  exact hh.trans hsquares

/-- One may also prepend a SECOND independent contraction. -/
theorem two_fixed_anchors_row_contraction
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (B : ι → E → F) (T U : E → E)
    (hB : ∀ z, (∑ i : ι, ‖B i z‖ ^ 2) ≤ ‖z‖ ^ 2)
    (hT : ∀ z, ‖T z‖ ≤ ‖z‖)
    (hU : ∀ z, ‖U z‖ ≤ ‖z‖)
    (z : E) :
    (∑ i : ι, ‖B i (T (U z))‖ ^ 2) ≤ ‖z‖ ^ 2 := by
  have hTU : ∀ z, ‖T (U z)‖ ≤ ‖z‖ := by
    intro y
    exact (hT (U y)).trans (hU y)
  exact fixed_anchor_row_contraction B (fun y => T (U y)) hB hTU z

end OpenAI086

end

-- Original module: OpenAI086.NormedAdaptiveBessel
section

/-!
# Bessel assembly on arbitrary normed spaces

Unlike the finite-real precursor, these lemmas do not depend on coordinates,
finite dimension, real-valued inputs or commutation of layers.  The codomain
of the row maps is any fixed normed additive group, so complex Hilbert spaces
are covered.  The layer Bessel and row Bessel hypotheses remain explicit:
this module is not the projection-specific statement of Lemma 3.3.
-/

namespace OpenAI086

/-- For each row, select one member of a finite Bessel family.  The
row and block Bessel hypotheses imply a bound without a row-count loss.
This is valid for any two normed additive groups. -/
theorem normed_adaptive_row_bessel
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {Row Block : Type*} [Fintype Row] [Fintype Block]
    (B : Row → X → Y) (signal : Block → X)
    (choice : Row → Block) (E : ℝ)
    (hrow : ∀ y : X, (∑ r : Row, ‖B r y‖ ^ 2) ≤ ‖y‖ ^ 2)
    (hblock : (∑ b : Block, ‖signal b‖ ^ 2) ≤ E) :
    (∑ r : Row, ‖B r (signal (choice r))‖ ^ 2) ≤ E := by
  classical
  have hone (r : Row) :
      (∑ b : Block,
        if b = choice r then ‖B r (signal b)‖ ^ 2 else 0) =
          ‖B r (signal (choice r))‖ ^ 2 := by simp
  calc
    (∑ r : Row, ‖B r (signal (choice r))‖ ^ 2) =
        ∑ r : Row, ∑ b : Block,
          if b = choice r then ‖B r (signal b)‖ ^ 2 else 0 := by
            apply Finset.sum_congr rfl
            intro r _
            exact (hone r).symm
    _ = ∑ b : Block, ∑ r : Row,
          if b = choice r then ‖B r (signal b)‖ ^ 2 else 0 := by
            rw [Finset.sum_comm]
    _ ≤ ∑ b : Block, ∑ r : Row, ‖B r (signal b)‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro b _
          apply Finset.sum_le_sum
          intro r _
          by_cases h : b = choice r
          · simp [h]
          · simp [h, sq_nonneg]
    _ ≤ ∑ b : Block, ‖signal b‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro b _
          exact hrow (signal b)
    _ ≤ E := hblock

/-- The first layer is applied first.  A row can choose its own block
independently at every layer; the chosen maps need not be linear or commute. -/
def normedAdaptiveWord
    {X : Type*} {Row Layer Block : Type*}
    (Q : Layer → Block → X → X) (choice : Layer → Row → Block)
    (r : Row) : List Layer → X → X
  | [], x => x
  | i :: rest, x =>
      normedAdaptiveWord Q choice r rest (Q i (choice i r) x)

/-- Dimension-free and depth-free layered Bessel assembly.  The codomain
of each row operator is a normed group, not necessarily the scalar field.
Each layer is allowed to be noncommuting and nonlinear; only its declared
Bessel energy estimate is used. -/
theorem normed_adaptive_noncommuting_row_bessel
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {Row Layer Block : Type*} [Fintype Row] [Fintype Block]
    (Q : Layer → Block → X → X)
    (choice : Layer → Row → Block)
    (hblock : ∀ i : Layer, ∀ y : X,
      (∑ b : Block, ‖Q i b y‖ ^ 2) ≤ ‖y‖ ^ 2) :
    ∀ (layers : List Layer) (B : Row → X → Y),
      (∀ y : X, (∑ r : Row, ‖B r y‖ ^ 2) ≤ ‖y‖ ^ 2) →
      ∀ x : X,
        (∑ r : Row,
          ‖B r (normedAdaptiveWord Q choice r layers x)‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  classical
  intro layers
  induction layers with
  | nil =>
      intro B hrow x
      simpa [normedAdaptiveWord] using hrow x
  | cons i rest ih =>
      intro B hrow x
      have hrest : ∀ y : X,
          (∑ r : Row,
            ‖B r (normedAdaptiveWord Q choice r rest y)‖ ^ 2) ≤
            ‖y‖ ^ 2 := by
        intro y
        exact ih B hrow y
      have hstep := normed_adaptive_row_bessel
        (fun r y => B r (normedAdaptiveWord Q choice r rest y))
        (fun b : Block => Q i b x) (choice i) (‖x‖ ^ 2)
        hrest (hblock i x)
      simpa only [normedAdaptiveWord] using hstep

/-- Full sum over all noncommuting words, now in an arbitrary normed
space.  This is the abstract Bessel iteration underlying Lemma 3.3. -/
def normedLayeredBlockEnergy
    {X : Type*} [NormedAddCommGroup X]
    {Layer Block : Type*} [Fintype Block]
    (Q : Layer → Block → X → X) : List Layer → X → ℝ
  | [], x => ‖x‖ ^ 2
  | i :: rest, x => ∑ b : Block,
      normedLayeredBlockEnergy Q rest (Q i b x)

theorem normed_noncommuting_layered_bessel
    {X : Type*} [NormedAddCommGroup X]
    {Layer Block : Type*} [Fintype Block]
    (Q : Layer → Block → X → X)
    (hblock : ∀ i : Layer, ∀ y : X,
      (∑ b : Block, ‖Q i b y‖ ^ 2) ≤ ‖y‖ ^ 2)
    (layers : List Layer) (x : X) :
    normedLayeredBlockEnergy Q layers x ≤ ‖x‖ ^ 2 := by
  classical
  induction layers generalizing x with
  | nil => exact le_rfl
  | cons i rest ih =>
      change (∑ b : Block, normedLayeredBlockEnergy Q rest (Q i b x)) ≤ ‖x‖ ^ 2
      calc
        (∑ b : Block, normedLayeredBlockEnergy Q rest (Q i b x)) ≤
            ∑ b : Block, ‖Q i b x‖ ^ 2 := by
              apply Finset.sum_le_sum
              intro b _
              exact ih (Q i b x)
        _ ≤ ‖x‖ ^ 2 := hblock i x

end OpenAI086

end
