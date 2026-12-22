import Mathlib

/-!
# Section 3.1 of the manuscript (p. 6-7): spatial packing and Lemma 3.1

* `spatial_packing`: if `Σ_{I ∋ y} a_I ≤ A` for almost every `y ∈ J` and all `I ⊆ J`, then
  `Σ_I |I| a_I ≤ A |J|` (Tonelli).  Stated for measurable sets and `ℝ≥0∞` weights.
* `gen`: the generations of an attempt recursion, `children R` being the new roots of `R`.
* `gen_sum`: generation `n` has total length at most `ρⁿ |J|`.
* **Lemma 3.1** (`packing_of_attempts`): the roots of the first `N` generations, `J`
  included, have total length at most `|J| / (1 - ρ)`; contributions at most `A |R|` per
  root add up to at most `A |J| / (1 - ρ)`.  The construction is finite, so finitely many
  generations cover all roots; the bound is uniform in `N`.
* `union_fraction`: several stopping requirements with fractions `ρ_a` give the fraction
  `Σ_a ρ_a` (the remark after Lemma 3.1).
-/

namespace OpenAI086.Manuscript.Packing

open Finset MeasureTheory
open scoped ENNReal

noncomputable section

/-- **The spatial packing principle.** -/
theorem spatial_packing {ι : Type*} (J : Set ℝ) (I : Finset ι) (S : ι → Set ℝ)
    (hS : ∀ i ∈ I, MeasurableSet (S i)) (hSJ : ∀ i ∈ I, S i ⊆ J) (a : ι → ℝ≥0∞) (A : ℝ≥0∞)
    (h : ∀ᵐ y ∂(volume.restrict J), ∑ i ∈ I, (S i).indicator (fun _ => a i) y ≤ A) :
    ∑ i ∈ I, volume (S i) * a i ≤ A * volume J := by
  have e1 : ∀ i ∈ I, volume (S i) * a i =
      ∫⁻ y, (S i).indicator (fun _ => a i) y ∂(volume.restrict J) := by
    intro i hi
    rw [lintegral_indicator_const (hS i hi), Measure.restrict_apply (hS i hi),
      Set.inter_eq_left.mpr (hSJ i hi), mul_comm]
  rw [sum_congr rfl e1, ← lintegral_finsetSum (f := fun i y => (S i).indicator (fun _ => a i) y) I
    fun i hi => measurable_const.indicator (hS i hi)]
  calc ∫⁻ y, ∑ i ∈ I, (S i).indicator (fun _ => a i) y ∂(volume.restrict J)
      ≤ ∫⁻ _y, A ∂(volume.restrict J) := lintegral_mono_ae h
    _ = A * volume J := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- A sum over a union of finsets is at most the sum of the sums, for nonnegative terms. -/
theorem sum_biUnion_le_nn {ι α : Type*} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x =
        ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := sum_union_inter
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg fun x _ => hf x
    linarith

section Attempts

variable {α : Type*} [DecidableEq α] (children : α → Finset α) (J : α)

/-- The roots of generation `n`. -/
def gen : ℕ → Finset α
  | 0 => {J}
  | n + 1 => (gen n).biUnion children

variable {children J} {len : α → ℝ} (hlen : ∀ R, 0 ≤ len R) {ρ : ℝ}
  (hch : ∀ R, ∑ R' ∈ children R, len R' ≤ ρ * len R)

include hlen hch in
theorem gen_sum (hρ0 : 0 ≤ ρ) (n : ℕ) : ∑ R ∈ gen children J n, len R ≤ ρ ^ n * len J := by
  induction n with
  | zero =>
    show ∑ R ∈ ({J} : Finset α), len R ≤ ρ ^ 0 * len J
    rw [sum_singleton, pow_zero, one_mul]
  | succ n ih =>
    show ∑ R ∈ (gen children J n).biUnion children, len R ≤ ρ ^ (n + 1) * len J
    calc ∑ R ∈ (gen children J n).biUnion children, len R
        ≤ ∑ R ∈ gen children J n, ∑ R' ∈ children R, len R' :=
          sum_biUnion_le_nn _ _ _ hlen
      _ ≤ ∑ R ∈ gen children J n, ρ * len R := sum_le_sum fun R _ => hch R
      _ = ρ * ∑ R ∈ gen children J n, len R := (mul_sum _ _ _).symm
      _ ≤ ρ * (ρ ^ n * len J) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (n + 1) * len J := by ring

theorem geom_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ n ∈ range N, ρ ^ n ≤ 1 / (1 - ρ) := by
  have hg : (∑ n ∈ range N, ρ ^ n) * (1 - ρ) = 1 - ρ ^ N := by
    linear_combination -(geom_sum_mul ρ N)
  rw [le_div_iff₀ (sub_pos.mpr hρ1)]
  have := pow_nonneg hρ0 N
  linarith

include hlen hch in
/-- **Lemma 3.1 (packing of attempts).** -/
theorem packing_of_attempts (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ n ∈ range N, ∑ R ∈ gen children J n, len R ≤ len J / (1 - ρ) := by
  calc ∑ n ∈ range N, ∑ R ∈ gen children J n, len R
      ≤ ∑ n ∈ range N, ρ ^ n * len J := sum_le_sum fun n _ => gen_sum hlen hch hρ0 n
    _ = (∑ n ∈ range N, ρ ^ n) * len J := (sum_mul _ _ _).symm
    _ ≤ 1 / (1 - ρ) * len J := mul_le_mul_of_nonneg_right (geom_le hρ0 hρ1 N) (hlen J)
    _ = len J / (1 - ρ) := by ring

include hlen hch in
/-- **Lemma 3.1, contributions.** -/
theorem packing_contributions (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {A : ℝ} (hA : 0 ≤ A)
    (contrib : α → ℝ) (hc : ∀ R, contrib R ≤ A * len R) (N : ℕ) :
    ∑ n ∈ range N, ∑ R ∈ gen children J n, contrib R ≤ A * (len J / (1 - ρ)) := by
  calc ∑ n ∈ range N, ∑ R ∈ gen children J n, contrib R
      ≤ ∑ n ∈ range N, ∑ R ∈ gen children J n, A * len R :=
        sum_le_sum fun n _ => sum_le_sum fun R _ => hc R
    _ = A * ∑ n ∈ range N, ∑ R ∈ gen children J n, len R := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ => (mul_sum _ _ _).symm
    _ ≤ A * (len J / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left (packing_of_attempts hlen hch hρ0 hρ1 N) hA

end Attempts

/-- **Several stopping requirements.**  If the new roots are the union of families with
fractions `ρ_a`, the union has fraction `Σ_a ρ_a`. -/
theorem union_fraction {α : Type*} [DecidableEq α] {s : ℕ} (fam : Fin s → α → Finset α)
    {len : α → ℝ} (hlen : ∀ R, 0 ≤ len R) (ρa : Fin s → ℝ)
    (h : ∀ a R, ∑ R' ∈ fam a R, len R' ≤ ρa a * len R) (R : α) :
    ∑ R' ∈ univ.biUnion (fun a => fam a R), len R' ≤ (∑ a, ρa a) * len R := by
  calc ∑ R' ∈ univ.biUnion (fun a => fam a R), len R'
      ≤ ∑ a, ∑ R' ∈ fam a R, len R' := sum_biUnion_le_nn _ _ _ hlen
    _ ≤ ∑ a, ρa a * len R := sum_le_sum fun a _ => h a R
    _ = (∑ a, ρa a) * len R := (sum_mul _ _ _).symm

end

end OpenAI086.Manuscript.Packing

#print axioms OpenAI086.Manuscript.Packing.packing_of_attempts
#print axioms OpenAI086.Manuscript.Packing.spatial_packing
