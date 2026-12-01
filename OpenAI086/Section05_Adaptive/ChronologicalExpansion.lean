import Mathlib
import OpenAI086.Native.LocalForm

/-! Section 5.3, Lemma 5.5: exact chronological expansion at any finite
accuracy cutoff.  Each update affects exactly one slot. Terms with two
earlier increments are counted at the time of the second increment; the
other two slots are the actual residuals immediately before that update.
This is the algebraic identity, not the analytic decay of the terminal
residuals or the construction of adaptive fits. -/
namespace OpenAI086
open scoped BigOperators

variable {R : Type*} [CommRing R]

def v216Product (r : Fin 4 → R) : R := r 0 * r 1 * r 2 * r 3

def v216Update (r : Fin 4 → R) (i : Fin 4) (x : R) : Fin 4 → R :=
  fun j => r j - if j = i then x else 0

def v216One (r : Fin 4 → R) (i : Fin 4) (x : R) : R :=
  v216Product (fun j => if j = i then x else r j)

def v216Two (r : Fin 4 → R) (i j : Fin 4) (x y : R) : R :=
  if i = j then 0 else v216Product (fun a => if a = i then x else if a = j then y else r a)

/-- Removing the next update from the terminal residual creates exactly
one new single-increment term. -/
theorem v216_product_step (r : Fin 4 → R) (i : Fin 4) (x : R) :
    v216Product r = v216Product (v216Update r i x) +
      v216One (v216Update r i x) i x := by
  fin_cases i <;> simp [v216Product, v216Update, v216One] <;> ring

/-- An earlier frozen increment is unaffected when the update has the
same slot. Otherwise the difference is the actual two-earliest term. -/
theorem v216_single_step (r : Fin 4 → R) (i j : Fin 4) (x y : R) :
    v216One r i x = v216One (v216Update r j y) i x + v216Two r i j x y := by
  fin_cases i <;> fin_cases j <;>
    simp [v216Product, v216Update, v216One, v216Two] <;> ring

def v216Residual (f : Fin 4 → R) (slot : ℕ → Fin 4) (d : ℕ → R) : ℕ → Fin 4 → R
  | 0 => f
  | n+1 => v216Update (v216Residual f slot d n) (slot n) (d n)

/-- The residual really is the original input minus all earlier increments
in that particular slot. -/
theorem v216_residual_eq (f : Fin 4 → R) (slot : ℕ → Fin 4) (d : ℕ → R)
    (n : ℕ) (i : Fin 4) :
    v216Residual f slot d n i = f i - ∑ t ∈ Finset.range n, (if i = slot t then d t else 0) := by
  induction n with
  | zero => simp [v216Residual]
  | succ n ih =>
    rw [v216Residual, v216Update, ih, Finset.sum_range_succ]
    ring

/-- Finite remainder: the zero-increment term and all terms with just one
increment. Earlier increments in the same role telescope in this sum. -/
def v216Remainder (f : Fin 4 → R) (slot : ℕ → Fin 4) (d : ℕ → R) (n : ℕ) : R :=
  v216Product (v216Residual f slot d n) +
    ∑ u ∈ Finset.range n, v216One (v216Residual f slot d n) (slot u) (d u)

/-- At each level the difference between consecutive remainders is
exactly the sum of tuples whose second earliest level is that level. -/
theorem v216_remainder_step (f : Fin 4 → R) (slot : ℕ → Fin 4) (d : ℕ → R) (n : ℕ) :
    v216Remainder f slot d n = v216Remainder f slot d (n+1) +
      ∑ u ∈ Finset.range n, v216Two (v216Residual f slot d n) (slot u) (slot n) (d u) (d n) := by
  let r := v216Residual f slot d n
  let r' := v216Update r (slot n) (d n)
  have hs : (∑ u ∈ Finset.range n, v216One r (slot u) (d u)) =
      (∑ u ∈ Finset.range n, v216One r' (slot u) (d u)) +
        ∑ u ∈ Finset.range n, v216Two r (slot u) (slot n) (d u) (d n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u _ => v216_single_step r (slot u) (slot n) (d u) (d n))
  have hp := v216_product_step r (slot n) (d n)
  unfold v216Remainder
  rw [Finset.sum_range_succ]
  change v216Product r + (∑ u ∈ Finset.range n, v216One r (slot u) (d u)) =
    v216Product r' + ((∑ u ∈ Finset.range n, v216One r' (slot u) (d u)) +
      v216One r' (slot n) (d n)) + _
  rw [hp, hs]
  ring

/-- Exact finite-cutoff identity of Lemma 5.5 (pointwise product).
The triangular sum indexes every pair of different slots exactly once. -/
theorem v216_two_earliest_expansion (f : Fin 4 → R) (slot : ℕ → Fin 4)
    (d : ℕ → R) (N : ℕ) :
    v216Product f = v216Remainder f slot d N +
      ∑ t ∈ Finset.range N, ∑ u ∈ Finset.range t,
        v216Two (v216Residual f slot d t) (slot u) (slot t) (d u) (d t) := by
  induction N with
  | zero => simp [v216Remainder, v216Residual]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, v216_remainder_step f slot d n]
    ring

/-- Cyclic updates as in the manuscript, with at most t earlier choices
at each second level. The filter discards same-role pairs. -/
def v216CyclicSlot (t : ℕ) : Fin 4 := ⟨t % 4, Nat.mod_lt _ (by decide)⟩

theorem v216_tuple_count (slot : ℕ → Fin 4) (t : ℕ) :
    ((Finset.range t).filter (fun u => slot u ≠ slot t)).card ≤ t := by
  simpa using Finset.card_le_card (Finset.filter_subset (fun u => slot u ≠ slot t) (Finset.range t))

/-- Actual progression-coordinate specialization, not a sampled model.
Here d t is the physical increment function in the updated slot. -/
theorem v216_progression_expansion (f : Fin 4 → ℝ → ℂ) (slot : ℕ → Fin 4)
    (d : ℕ → ℝ → ℂ) (N : ℕ) (x t : ℝ) :
    v216Product (fun j => f j (progressionCoordinate x t j)) =
      v216Remainder (fun j => f j (progressionCoordinate x t j)) slot
        (fun u => d u (progressionCoordinate x t (slot u))) N +
      ∑ j ∈ Finset.range N, ∑ u ∈ Finset.range j,
        v216Two (v216Residual (fun a => f a (progressionCoordinate x t a)) slot
          (fun v => d v (progressionCoordinate x t (slot v))) j)
          (slot u) (slot j) (d u (progressionCoordinate x t (slot u)))
          (d j (progressionCoordinate x t (slot j))) :=
  v216_two_earliest_expansion _ _ _ _

/-! The next identity transports the preceding finite expansion to the
actual local form, provided its finite summands are integrable. -/
open MeasureTheory

noncomputable def v216PhysicalRemainder (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (N : ℕ) (z : ℝ × ℝ) : ℂ :=
  w z.1 z.2 * v216Remainder (fun j => f j (progressionCoordinate z.1 z.2 j)) slot
    (fun u => d u (progressionCoordinate z.1 z.2 (slot u))) N

noncomputable def v216PhysicalPair (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (t u : ℕ) (z : ℝ × ℝ) : ℂ :=
  w z.1 z.2 * v216Two
    (v216Residual (fun j => f j (progressionCoordinate z.1 z.2 j)) slot
      (fun v => d v (progressionCoordinate z.1 z.2 (slot v))) t)
    (slot u) (slot t) (d u (progressionCoordinate z.1 z.2 (slot u)))
    (d t (progressionCoordinate z.1 z.2 (slot t)))

theorem v216_local_integrand_expansion (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (N : ℕ) (z : ℝ × ℝ) :
    Native.localIntegrand w f z = v216PhysicalRemainder w f slot d N z +
      ∑ t ∈ Finset.range N, ∑ u ∈ Finset.range t, v216PhysicalPair w f slot d t u z := by
  have h := congrArg (fun a : ℂ => w z.1 z.2*a)
    (v216_progression_expansion f slot d N z.1 z.2)
  simpa only [Native.localIntegrand, Fin.prod_univ_four, v216Product,
    v216PhysicalRemainder, v216PhysicalPair, mul_add, Finset.mul_sum, mul_assoc] using h

/-- The actual Bochner integrals of the chronological tuples, with exact
scale r^(-2). All integrability premises are explicit; the analytic
terminal-residual decay remains open. -/
theorem v216_local_form_expansion (r : ℝ) (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (N : ℕ)
    (hi : Integrable (Native.localIntegrand w f) (volume : Measure (ℝ × ℝ)))
    (hr : Integrable (v216PhysicalRemainder w f slot d N) (volume : Measure (ℝ × ℝ)))
    (hp : ∀ t < N, ∀ u < t, Integrable (v216PhysicalPair w f slot d t u)
      (volume : Measure (ℝ × ℝ))) :
    fourLinearLocalForm r w f = (r:ℂ)⁻¹^2 *
      ((∫ z : ℝ × ℝ, v216PhysicalRemainder w f slot d N z) +
        ∑ t ∈ Finset.range N, ∑ u ∈ Finset.range t,
          ∫ z : ℝ × ℝ, v216PhysicalPair w f slot d t u z) := by
  rw [Native.local_fubini r w f hi]
  congr 1
  have hsum (t : ℕ) (ht : t ∈ Finset.range N) : Integrable
      (fun z : ℝ × ℝ => ∑ u ∈ Finset.range t, v216PhysicalPair w f slot d t u z) volume :=
    integrable_finset_sum _ (fun u hu => hp t (Finset.mem_range.mp ht) u (Finset.mem_range.mp hu))
  have hall : Integrable (fun z : ℝ × ℝ => ∑ t ∈ Finset.range N, ∑ u ∈ Finset.range t,
      v216PhysicalPair w f slot d t u z) volume := integrable_finset_sum _ hsum
  rw [show Native.localIntegrand w f = (fun z => v216PhysicalRemainder w f slot d N z +
    ∑ t ∈ Finset.range N, ∑ u ∈ Finset.range t, v216PhysicalPair w f slot d t u z) from
      funext (v216_local_integrand_expansion w f slot d N), integral_add hr hall,
      integral_finset_sum _ hsum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  exact integral_finset_sum _ (fun u hu => hp t (Finset.mem_range.mp ht) u (Finset.mem_range.mp hu))

end OpenAI086
