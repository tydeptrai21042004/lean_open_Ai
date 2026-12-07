import OpenAI086.Section10_Completion.ChronologicalCutoff
import OpenAI086.Versioned.PaperV54RetainedAbsorption
import OpenAI086.PaperProofs.PaperAttemptTreePacking

/-! Sections 10.1--10.4: combine the raw retained-cell estimate with a
quarter-mass restart tree, then sum the actual chronological tuple costs.
The analytic production of the retained estimates and the restart data
remains an explicit obligation; this is not Proposition 2.3 itself. -/
namespace OpenAI086
open scoped BigOperators
open MeasureTheory
noncomputable section

/-- Each node is charged at most once per generation. No bound on the
number of generations, nodes, or labels enters the cost estimate. -/
structure V23830RestartData (R : Type*) [DecidableEq R] where
  level : ℕ → Finset R
  parent : R → R
  root : R
  len : R → ℝ
  cost : R → ℝ
  cutoff : ℕ
  root_level : level 0 = {root}
  len_nonneg : ∀ r, 0 ≤ len r
  parent_mem : ∀ n r, r ∈ level (n+1) → parent r ∈ level n
  quarter : ∀ n r, r ∈ level n →
    (∑ s ∈ (level (n+1)).filter (fun s => parent s = r), len s) ≤ (1/4:ℝ)*len r

def V23830RestartData.total {R : Type*} [DecidableEq R] (d : V23830RestartData R) : ℝ :=
  ∑ n ∈ Finset.range d.cutoff, ∑ r ∈ d.level n, d.cost r

/-- The restart factor 4/3 is derived from local child mass, not supplied
as an assumed global estimate. -/
theorem v23830_restart_bound {R : Type*} [DecidableEq R] (d : V23830RestartData R)
    (a : ℝ) (ha : 0 ≤ a) (hc : ∀ r, d.cost r ≤ a*d.len r) :
    d.total ≤ (4/3:ℝ)*a*d.len d.root := by
  have h := (v29_attempt_tree_packing d.level d.parent d.root d.len d.cost a (1/4)
    d.root_level d.len_nonneg ha (by norm_num) (by norm_num) d.parent_mem d.quarter hc d.cutoff).2
  unfold V23830RestartData.total
  calc
    _ ≤ a*d.len d.root/(1-1/4) := h
    _ = _ := by ring

/-- Turn the actual retained-cell estimate into the bound after all
restarts. All constants are fixed across the restart tree. -/
theorem v23830_retained_restarts {R : Type*} [DecidableEq R] (d : V23830RestartData R)
    (η α ε C C0 C5 β K G CN A B E : ℝ) (err : R → ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hα : 0 < α) (hε : 0 < ε)
    (hC : 0 ≤ C) (hgap : α*C < ε/2) (hC0 : 0 < C0) (hK0 : 0 ≤ K+2)
    (hβ : 0 ≤ β) (hsidegap : C5*β ≤ 1/8)
    (hK : K+2 ≤ C0*(Int.ceil (η^(-α)) : ℝ)^C5)
    (hG : G ≤ (Int.ceil (η^(-α)) : ℝ)^(1/8:ℝ))
    (hCN : 0 ≤ CN) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (herr : ∀ r, err r ≤ E*η^(min (ε/2) (α/4))*d.len r)
    (hcost : ∀ r, d.cost r ≤ (A*η^ε*(Int.ceil (η^(-α)) : ℝ)^C +
      B*(1+CN)*(Int.ceil (η^(-α)) : ℝ)^(-1/2:ℝ)*G*(K+2)^β)*d.len r+err r) :
    d.total ≤ (4/3:ℝ)*(A*2^C+B*C0^β+E)*η^(min (ε/2) (α/4))*(1+CN)*d.len d.root := by
  let a := (A*2^C+B*C0^β+E)*η^(min (ε/2) (α/4))*(1+CN)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc (r : R) : d.cost r ≤ a*d.len r :=
    v54_retained_quality_power η α ε C C0 C5 β K G CN (d.len r) (d.cost r) (err r) A B E
      hη hη1 hα hε hC hgap hC0 hK0 hβ hsidegap hK hG hCN (d.len_nonneg r) hA hB hE (herr r) (hcost r)
  calc
    _ ≤ (4/3:ℝ)*a*d.len d.root := v23830_restart_bound d a ha hc
    _ = _ := by dsimp [a]; ring

/-- Use the actual quality parameter η = exp(-k^θ). The restart
cost estimate has a fixed prefactor D, not an extra depth-dependent loss. -/
theorem v23830_tuple_from_restarts {R : Type*} [DecidableEq R]
    (d : V23830RestartData R) (k θ c CN D rootLength tuple : ℝ)
    (hD : 0 ≤ D) (hCN : 0 ≤ CN) (hlen : d.len d.root ≤ rootLength)
    (hassign : tuple ≤ d.total)
    (hlocal : ∀ r, d.cost r ≤ (3/4:ℝ)*D*(Real.exp (-k^θ))^c*(1+CN)*d.len r) :
    tuple ≤ D*Real.exp (-c*k^θ)*(1+CN)*rootLength := by
  have hexp : (Real.exp (-k^θ))^c = Real.exp (-c*k^θ) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  let a := (3/4:ℝ)*D*(Real.exp (-k^θ))^c*(1+CN)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  calc
    tuple ≤ d.total := hassign
    _ ≤ (4/3:ℝ)*a*d.len d.root := v23830_restart_bound d a ha hlocal
    _ ≤ (4/3:ℝ)*a*rootLength := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = _ := by dsimp [a]; rw [hexp]; ring

/-- Choose the initial accuracy uniformly before any tree or C_N is
chosen, allowing the fixed restart and segment overhead D. -/
theorem v23830_uniform_absorption_budget (A c θ b K D : ℝ)
    (hA : 2 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hb : 0 < b) (hD : 0 < D) :
    ∃ k : ℝ, K ≤ k ∧ 1 ≤ k ∧
      Summable (fun j : ℕ => ((j:ℝ)+12)*Real.exp (-c*(v42Accuracy A k j)^θ)) ∧
      D*(∑' j : ℕ, ((j:ℝ)+12)*Real.exp (-c*(v42Accuracy A k j)^θ)) ≤ b := by
  obtain ⟨k,hK,hk,hs,ht⟩ := v42_choose_accuracy_start A c θ (b/D) K 12 hA hc hθ
    (div_pos hb hD) (by decide)
  refine ⟨k,hK,hk,hs,?_⟩
  calc
    _ ≤ D*(b/D) := mul_le_mul_of_nonneg_left ht hD.le
    _ = b := by field_simp [hD.ne']

/-- With a fixed multiplicative overhead D in the per-tuple estimate,
perform the actual triangular cutoff and residual passage. The leading
levels and residual must still be constructed by Sections 5--9. -/
theorem v23830_chronological_absorb (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ)
    (A c θ k initial CN R D ε : ℝ) (hCN : 0 ≤ CN) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hi : ∀ I ∈ S, Integrable (Native.localIntegrand (w I) f) (volume : Measure (ℝ × ℝ)))
    (hp : ∀ I ∈ S, ∀ t u, u < t → Integrable (v216PhysicalPair (w I) f slot (d I) t u)
      (volume : Measure (ℝ × ℝ)))
    (hfirst : (∑ t ∈ Finset.range 12, ∑ u ∈ Finset.range t, v225TupleCost L S w f slot d t u) ≤ initial*R)
    (hlater : ∀ j u : ℕ, u < j+12 → v225TupleCost L S w f slot d (j+12) u ≤
      D*Real.exp (-c*(v42Accuracy A k j)^θ)*(1+CN)*R)
    (hlim : Filter.Tendsto (fun n => v225RemainderCost L S w f slot d (12+n)) Filter.atTop (nhds 0))
    (hs : Summable (fun j : ℕ => ((j:ℝ)+12)*Real.exp (-c*(v42Accuracy A k j)^θ)))
    (ht : (∑' j : ℕ, ((j:ℝ)+12)*Real.exp (-c*(v42Accuracy A k j)^θ)) ≤ ε) :
    v219RealLocalSum L S w f ≤ (initial+D*ε+D*ε*CN)*R := by
  have hcut (n : ℕ) := v57_tuple_cutoff_bound (fun j => Finset.range (j+12))
    (fun j u => v225TupleCost L S w f slot d (j+12) u)
    (fun j => Real.exp (-c*(v42Accuracy A k j)^θ)) 1 CN (D*R) ε 12 n
    (by norm_num) hCN (mul_nonneg hD hR) (fun _ => (Real.exp_pos _).le)
    (fun j => by simp [Nat.cast_add]) (fun j u hu => by
      calc
        _ ≤ D*Real.exp (-c*(v42Accuracy A k j)^θ)*(1+CN)*R := hlater j u (Finset.mem_range.mp hu)
        _ = _ := by ring) hs ht
  have hb (n : ℕ) : v219RealLocalSum L S w f - v225RemainderCost L S w f slot d (12+n) ≤
      (initial+D*ε+D*ε*CN)*R := by
    have h := v225_actual_cutoff L S w f slot d (12+n) hi (fun I hI t _ u hu => hp I hI t u hu)
    rw [Finset.sum_range_add] at h
    have he : (∑ j ∈ Finset.range n, ∑ u ∈ Finset.range (12+j),
        v225TupleCost L S w f slot d (12+j) u) =
        ∑ j ∈ Finset.range n, ∑ u ∈ Finset.range (j+12),
          v225TupleCost L S w f slot d (j+12) u := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_comm 12 j]
    rw [he] at h
    have htail := hcut n
    linarith [hfirst, htail]
  have hl : Filter.Tendsto (fun n => v219RealLocalSum L S w f - v225RemainderCost L S w f slot d (12+n))
      Filter.atTop (nhds (v219RealLocalSum L S w f)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hlim)
  exact le_of_tendsto hl (Filter.Eventually.of_forall hb)

/-- Actual chronological local sum controlled by per-attempt bounds.
In contrast to a tuple-level hypothesis, the right-hand side is obtained
by charging each tuple to its finite restart family. Construction of the
families and the analytic retained estimates is still required. -/
theorem v23830_actual_from_restarts {X : Type*} [DecidableEq X]
    (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ)
    (slot : ℕ → Fin 4) (d : V41Cell → ℕ → ℝ → ℂ)
    (A c θ k initial CN R D ε : ℝ) (hCN : 0 ≤ CN) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (restart : ℕ → ℕ → V23830RestartData X)
    (hi : ∀ I ∈ S, Integrable (Native.localIntegrand (w I) f) (volume : Measure (ℝ × ℝ)))
    (hp : ∀ I ∈ S, ∀ t u, u < t → Integrable (v216PhysicalPair (w I) f slot (d I) t u)
      (volume : Measure (ℝ × ℝ)))
    (hfirst : (∑ t ∈ Finset.range 12, ∑ u ∈ Finset.range t, v225TupleCost L S w f slot d t u) ≤ initial*R)
    (hlen : ∀ j u, u < j+12 → (restart j u).len (restart j u).root ≤ R)
    (hassign : ∀ j u, u < j+12 → v225TupleCost L S w f slot d (j+12) u ≤ (restart j u).total)
    (hlocal : ∀ j u, u < j+12 → ∀ r, (restart j u).cost r ≤
      (3/4:ℝ)*D*(Real.exp (-(v42Accuracy A k j)^θ))^c*(1+CN)*(restart j u).len r)
    (hlim : Filter.Tendsto (fun n => v225RemainderCost L S w f slot d (12+n)) Filter.atTop (nhds 0))
    (hs : Summable (fun j : ℕ => ((j:ℝ)+12)*Real.exp (-c*(v42Accuracy A k j)^θ)))
    (ht : (∑' j : ℕ, ((j:ℝ)+12)*Real.exp (-c*(v42Accuracy A k j)^θ)) ≤ ε) :
    v219RealLocalSum L S w f ≤ (initial+D*ε+D*ε*CN)*R := by
  apply v23830_chronological_absorb L S w f slot d A c θ k initial CN R D ε hCN hR hD hi hp hfirst
  · intro j u hu
    exact v23830_tuple_from_restarts (restart j u) (v42Accuracy A k j) θ c CN D R
      (v225TupleCost L S w f slot d (j+12) u) hD hCN (hlen j u hu) (hassign j u hu) (hlocal j u hu)
  · exact hlim
  · exact hs
  · exact ht

end
end OpenAI086
#print axioms OpenAI086.v23830_restart_bound
#print axioms OpenAI086.v23830_retained_restarts
#print axioms OpenAI086.v23830_chronological_absorb

#print axioms OpenAI086.v23830_tuple_from_restarts
#print axioms OpenAI086.v23830_uniform_absorption_budget

#print axioms OpenAI086.v23830_actual_from_restarts
