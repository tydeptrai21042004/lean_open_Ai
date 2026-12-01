import OpenAI086.Section05_Adaptive.PairComparison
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

/-- The terminal integrand is integrable as soon as the original form and
all finite chronological pair terms are integrable. No separate terminal
integrability assumption is required. -/
theorem v232_remainder_integrable (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (n : ℕ)
    (hi : Integrable (Native.localIntegrand w f) (volume : Measure (ℝ × ℝ)))
    (hp : ∀ t < n, ∀ u < t, Integrable (v216PhysicalPair w f slot d t u)
      (volume : Measure (ℝ × ℝ))) :
    Integrable (v216PhysicalRemainder w f slot d n) (volume : Measure (ℝ × ℝ)) := by
  have hs : Integrable (fun z : ℝ × ℝ => ∑ t ∈ Finset.range n,
      ∑ u ∈ Finset.range t, v216PhysicalPair w f slot d t u z) volume :=
    integrable_finset_sum _ (fun t ht => integrable_finset_sum _ (fun u hu =>
      hp t (Finset.mem_range.mp ht) u (Finset.mem_range.mp hu)))
  have he : v216PhysicalRemainder w f slot d n =
      fun z => Native.localIntegrand w f z - ∑ t ∈ Finset.range n,
        ∑ u ∈ Finset.range t, v216PhysicalPair w f slot d t u z := by
    funext z
    rw [v216_local_integrand_expansion w f slot d n z]
    ring
  rw [he]
  exact hi.sub hs

/-- The terminal physical residual at each role, using its own progression
coordinate. This is a function on the real line, not a sampled proxy. -/
def v232TerminalResidual (f : Fin 4 → ℝ → ℂ) (slot : ℕ → Fin 4)
    (d : ℕ → ℝ → ℂ) (n : ℕ) (j : Fin 4) (y : ℝ) : ℂ :=
  v216Residual (fun a => f a y) slot (fun u => d u y) n j

/-- The terminal one-fit input: the full cumulative fit in slot i, and
terminal residuals in the other three slots. -/
def v232TerminalOne (f : Fin 4 → ℝ → ℂ) (slot : ℕ → Fin 4)
    (d : ℕ → ℝ → ℂ) (n : ℕ) (i : Fin 4) : Fin 4 → ℝ → ℂ :=
  fun j y => if j = i then f j y - v232TerminalResidual f slot d n j y
    else v232TerminalResidual f slot d n j y

/-- The residual computation at each progression coordinate agrees with
the chronological residual evaluated on the two-dimensional progression. -/
theorem v232_terminal_residual_coordinate (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (n : ℕ) (j : Fin 4) (x t : ℝ) :
    v216Residual (fun a => f a (progressionCoordinate x t a)) slot
      (fun u => d u (progressionCoordinate x t (slot u))) n j =
      v232TerminalResidual f slot d n j (progressionCoordinate x t j) := by
  unfold v232TerminalResidual
  rw [v216_residual_eq, v216_residual_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : j = slot u
  · simp [h]
  · simp [h]

/-- The terminal integrand is the all-residual integrand plus four actual
one-fit integrands, independent of the chronological cutoff length. -/
theorem v232_terminal_integrand_five (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : ℕ → ℝ → ℂ) (n : ℕ) (z : ℝ × ℝ) :
    v216PhysicalRemainder w f slot d n z =
      Native.localIntegrand w (v232TerminalResidual f slot d n) z +
        ∑ i : Fin 4, Native.localIntegrand w (v232TerminalOne f slot d n i) z := by
  classical
  unfold v216PhysicalRemainder
  rw [v223_remainder_four_slots, mul_add, Finset.mul_sum]
  congr 1
  · simp only [Native.localIntegrand, Fin.prod_univ_four, v216Product,
      v232_terminal_residual_coordinate]
  · apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> simp [Native.localIntegrand, Fin.prod_univ_four, v216One,
      v216Product, v232TerminalOne, v232_terminal_residual_coordinate]

/-- Exact five-term Bochner-integral decomposition. The individual five
terms must be integrable: cancellation of their sum alone is insufficient. -/
theorem v232_terminal_integral_five (L : V41Lattice) (I : V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ) (n : ℕ)
    (h0 : Integrable (Native.localIntegrand (w I)
      (v232TerminalResidual f slot (d I) n)) (volume : Measure (ℝ × ℝ)))
    (h1 : ∀ i : Fin 4, Integrable (Native.localIntegrand (w I)
      (v232TerminalOne f slot (d I) n i)) (volume : Measure (ℝ × ℝ))) :
    v225ResidualIntegral L w f slot d I n =
      fourLinearLocalForm (L.scale I.1) (w I) (v232TerminalResidual f slot (d I) n) +
        ∑ i : Fin 4, fourLinearLocalForm (L.scale I.1) (w I)
          (v232TerminalOne f slot (d I) n i) := by
  unfold v225ResidualIntegral
  rw [show v216PhysicalRemainder (w I) f slot (d I) n =
    (fun z => Native.localIntegrand (w I) (v232TerminalResidual f slot (d I) n) z +
      ∑ i : Fin 4, Native.localIntegrand (w I) (v232TerminalOne f slot (d I) n i) z) from
        funext (v232_terminal_integrand_five (w I) f slot (d I) n)]
  rw [integral_add h0 (integrable_finset_sum _ (fun i _ => h1 i)),
    integral_finset_sum _ (fun i _ => h1 i), mul_add, Finset.mul_sum,
    Native.local_fubini _ _ _ h0]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (Native.local_fubini _ _ _ (h1 i)).symm

/-- A fixed finite tree needs only smallness of the five terminal forms.
The number of chronological updates does not enter the factor five.
Here the decay estimate is an analytic obligation, not a conclusion
proved by the finite expansion. -/
theorem v232_terminal_cost_bound (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ) (n : ℕ) (e : ℝ)
    (h0 : ∀ I ∈ S, Integrable (Native.localIntegrand (w I)
      (v232TerminalResidual f slot (d I) n)) (volume : Measure (ℝ × ℝ)))
    (h1 : ∀ I ∈ S, ∀ i : Fin 4, Integrable (Native.localIntegrand (w I)
      (v232TerminalOne f slot (d I) n i)) (volume : Measure (ℝ × ℝ)))
    (hsmall0 : ∀ I ∈ S, ‖fourLinearLocalForm (L.scale I.1) (w I)
      (v232TerminalResidual f slot (d I) n)‖ ≤ e)
    (hsmall1 : ∀ I ∈ S, ∀ i : Fin 4, ‖fourLinearLocalForm (L.scale I.1) (w I)
      (v232TerminalOne f slot (d I) n i)‖ ≤ e) :
    v225RemainderCost L S w f slot d n ≤ 5*e*(∑ I ∈ S, L.scale I.1) := by
  unfold v225RemainderCost
  calc
    _ ≤ ∑ I ∈ S, L.scale I.1 * (5*e) := by
      apply Finset.sum_le_sum
      intro I hI
      apply mul_le_mul_of_nonneg_left _ (L.scale_pos I.1).le
      rw [v232_terminal_integral_five L I w f slot d n (h0 I hI) (h1 I hI)]
      refine (norm_add_le _ _).trans ?_
      have hs : ‖∑ i : Fin 4, fourLinearLocalForm (L.scale I.1) (w I)
          (v232TerminalOne f slot (d I) n i)‖ ≤ ∑ _i : Fin 4, e :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hsmall1 I hI i))
      have hs' : ‖∑ i : Fin 4, fourLinearLocalForm (L.scale I.1) (w I)
          (v232TerminalOne f slot (d I) n i)‖ ≤ 4*e := by simpa using hs
      linarith [hsmall0 I hI]
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro I _; ring

/-- Smallness of the five forms on each fixed finite tree suffices for the
terminal convergence premise of the absorption proof. No uniform bound
on the sum of all cell lengths is needed for this limit. -/
theorem v232_terminal_cost_tendsto (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ) (e : ℕ → ℝ)
    (he : Filter.Tendsto e Filter.atTop (nhds 0))
    (h0 : ∀ n, ∀ I ∈ S, Integrable (Native.localIntegrand (w I)
      (v232TerminalResidual f slot (d I) (12+n))) (volume : Measure (ℝ × ℝ)))
    (h1 : ∀ n, ∀ I ∈ S, ∀ i : Fin 4, Integrable (Native.localIntegrand (w I)
      (v232TerminalOne f slot (d I) (12+n) i)) (volume : Measure (ℝ × ℝ)))
    (hs0 : ∀ n, ∀ I ∈ S, ‖fourLinearLocalForm (L.scale I.1) (w I)
      (v232TerminalResidual f slot (d I) (12+n))‖ ≤ e n)
    (hs1 : ∀ n, ∀ I ∈ S, ∀ i : Fin 4, ‖fourLinearLocalForm (L.scale I.1) (w I)
      (v232TerminalOne f slot (d I) (12+n) i)‖ ≤ e n) :
    Filter.Tendsto (fun n => v225RemainderCost L S w f slot d (12+n)) Filter.atTop (nhds 0) := by
  have hl : ∀ n : ℕ, 0 ≤ v225RemainderCost L S w f slot d (12+n) := by
    intro n
    unfold v225RemainderCost
    exact Finset.sum_nonneg (fun I _ => mul_nonneg (L.scale_pos I.1).le (norm_nonneg _))
  have hu : ∀ n : ℕ, v225RemainderCost L S w f slot d (12+n) ≤
      5*e n*(∑ I ∈ S, L.scale I.1) := fun n =>
    v232_terminal_cost_bound L S w f slot d (12+n) (e n) (h0 n) (h1 n) (hs0 n) (hs1 n)
  have ht : Filter.Tendsto (fun n => 5*e n*(∑ I ∈ S, L.scale I.1)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (5 : ℝ)) Filter.atTop (nhds 5)).mul he).mul
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => ∑ I ∈ S, L.scale I.1)
        Filter.atTop (nhds (∑ I ∈ S, L.scale I.1)))
  exact squeeze_zero hl hu ht

/-- The triangular cutoff inequality for the original normalized local
sum follows from Fubini, the exact chronological identity and triangle
inequalities. No abstract cutoff-bound premise is used. -/
theorem v225_actual_cutoff (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ) (n : ℕ)
    (hi : ∀ I ∈ S, Integrable (Native.localIntegrand (w I) f) (volume : Measure (ℝ × ℝ)))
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
      (hi I hI) (v232_remainder_integrable (w I) f slot (d I) n (hi I hI) (hp I hI)) (hp I hI)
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
      (fun I hI t _ u hu => hp I hI t u hu)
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
