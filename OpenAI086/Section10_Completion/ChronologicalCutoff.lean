import OpenAI086.Section05_Adaptive.ChronologicalExpansion
import OpenAI086.Section10_Completion.ActualAbsorptionBridge

/-! A bridge from the actual chronological Bochner integrals to V219CutoffData.
Unlike V219ExpansionInput this constructs the tuple set, cost, and cutoff
inequality explicitly. The uniform bounds for actual tuple integrals and
terminal residual decay are still needed from Sections 5–9. -/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators

def v225TupleIntegral (L : V41Lattice) (w : V41Cell → ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ)
    (I : V41Cell) (t u : ℕ) : ℂ :=
  ((L.scale I.1 : ℝ) : ℂ)⁻¹^2 *
    ∫ z : ℝ × ℝ, v216PhysicalPair (w I) f slot (d I) t u z

def v225ResidualIntegral (L : V41Lattice) (w : V41Cell → ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ)
    (I : V41Cell) (n : ℕ) : ℂ :=
  ((L.scale I.1 : ℝ) : ℂ)⁻¹^2 *
    ∫ z : ℝ × ℝ, v216PhysicalRemainder (w I) f slot (d I) n z

def v225TupleCost (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ) (t u : ℕ) : ℝ :=
  ∑ I ∈ S, L.scale I.1 * ‖v225TupleIntegral L w f slot d I t u‖

def v225RemainderCost (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ) (n : ℕ) : ℝ :=
  ∑ I ∈ S, L.scale I.1 * ‖v225ResidualIntegral L w f slot d I n‖

/-- The triangular cutoff inequality for the original normalized local
sum follows from Fubini, the exact chronological identity and triangle
inequalities. No abstract cutoff-bound premise is used. -/
theorem v225_actual_cutoff (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ) (n : ℕ)
    (hi : ∀ I ∈ S, Integrable (Native.localIntegrand (w I) f) (volume : Measure (ℝ × ℝ)))
    (hr : ∀ I ∈ S, Integrable (v216PhysicalRemainder (w I) f slot (d I) n)
      (volume : Measure (ℝ × ℝ)))
    (hp : ∀ I ∈ S, ∀ t < n, ∀ u < t, Integrable (v216PhysicalPair (w I) f slot (d I) t u)
      (volume : Measure (ℝ × ℝ))) :
    v219RealLocalSum L S w f ≤ v225RemainderCost L S w f slot d n +
      ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range t, v225TupleCost L S w f slot d t u := by
  classical
  have hlocal (I : V41Cell) (hI : I ∈ S) :
      ‖fourLinearLocalForm (L.scale I.1) (w I) f‖ ≤
        ‖v225ResidualIntegral L w f slot d I n‖ +
        ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range t, ‖v225TupleIntegral L w f slot d I t u‖ := by
    have he := v216_local_form_expansion (L.scale I.1) (w I) f slot (d I) n
      (hi I hI) (hr I hI) (hp I hI)
    simp only [mul_add, Finset.mul_sum] at he
    change fourLinearLocalForm (L.scale I.1) (w I) f =
      v225ResidualIntegral L w f slot d I n +
      ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range t, v225TupleIntegral L w f slot d I t u at he
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add_left
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun t _ => norm_sum_le _ _)
  unfold v219RealLocalSum v225RemainderCost v225TupleCost
  calc
    _ ≤ ∑ I ∈ S, L.scale I.1 * (‖v225ResidualIntegral L w f slot d I n‖ +
        ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range t, ‖v225TupleIntegral L w f slot d I t u‖) :=
      Finset.sum_le_sum (fun I hI => mul_le_mul_of_nonneg_left (hlocal I hI) (L.scale_pos I.1).le)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      exact Finset.sum_comm

/-- Construct the data required by the existing absorption bridge, using
actual integral costs. The first 12 levels are accounted for once; the
remaining triangular index has exactly j+12 possible earlier updates. -/
def v225_cutoff_data (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ)
    (A c θ k initial CN R : ℝ)
    (hi : ∀ I ∈ S, Integrable (Native.localIntegrand (w I) f) (volume : Measure (ℝ × ℝ)))
    (hr : ∀ I ∈ S, ∀ n, Integrable (v216PhysicalRemainder (w I) f slot (d I) n)
      (volume : Measure (ℝ × ℝ)))
    (hp : ∀ I ∈ S, ∀ t u, u < t → Integrable (v216PhysicalPair (w I) f slot (d I) t u)
      (volume : Measure (ℝ × ℝ)))
    (hfirst : (∑ t ∈ Finset.range 12, ∑ u ∈ Finset.range t, v225TupleCost L S w f slot d t u) ≤ initial*R)
    (hlater : ∀ j u : ℕ, u < j+12 → v225TupleCost L S w f slot d (j+12) u ≤
      Real.exp (-c*(v42Accuracy A k j)^θ)*(1+CN)*R)
    (hlim : Filter.Tendsto (fun n => v225RemainderCost L S w f slot d (12+n)) Filter.atTop (nhds 0)) :
    V219CutoffData A c θ k 1 initial CN R (v219RealLocalSum L S w f) := by
  refine {tuples := fun j => Finset.range (j+12),
    cost := fun j u => v225TupleCost L S w f slot d (j+12) u,
    remainder := fun n => v225RemainderCost L S w f slot d (12+n),
    count := ?_, tuple_bound := ?_, cutoff_bound := ?_, residual_limit := hlim}
  · intro j
    simp [Nat.cast_add]
  · intro j u hu
    exact hlater j u (Finset.mem_range.mp hu)
  · intro n
    have h := v225_actual_cutoff L S w f slot d (12+n) hi
      (fun I hI => hr I hI _) (fun I hI t _ u hu => hp I hI t u hu)
    rw [Finset.sum_range_add] at h
    have he : (∑ j ∈ Finset.range n, ∑ u ∈ Finset.range (12+j),
        v225TupleCost L S w f slot d (12+j) u) =
        ∑ j ∈ Finset.range n, ∑ u ∈ Finset.range (j+12),
          v225TupleCost L S w f slot d (j+12) u := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_comm 12 j]
    rw [he] at h
    linarith

end OpenAI086
