import OpenAI086.PaperProofs.PaperCubeMeshLimit

/-! V238.19: assemble the actual cell-average and continuous cube limits
under an explicit bounded continuous density obligation. This is not a proof
of density itself or the quantitative inverse theorem. -/
namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators Topology ENNReal
noncomputable section
local instance : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

/-- The actual discrete perturbation bound for cell averages. -/
theorem v23819_cell_cube_diff (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f g : V23814Circle → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:V23814Circle)) volume a b)
    (hg : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => g (x:V23814Circle)) volume a b)
    (hd : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => ‖f (x:V23814Circle)-g (x:V23814Circle)‖) volume a b)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ‖v27RawCube L (v23818Cells L f)-v27RawCube L (v23818Cells L g)‖ ≤
      8*((1/16:ℝ)*∫ x in (0:ℝ)..16, ‖f (x:V23814Circle)-g (x:V23814Circle)‖) := by
  exact (v23818_normalized_diff L hL _ _
    (v23818_cells_bound L hL f hf1) (v23818_cells_bound L hL g hg1)).trans
    (mul_le_mul_of_nonneg_left (v23818_full_cell_contract L hL f g hf hg hd) (by norm_num))

/-- The remaining approximation obligation is phrased in genuine circle L²
and real-interval L¹ norms, not in terms of convergence of the target cube. -/
def V23819BoundedDensity (f : V23814Circle → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : V23814Circle → ℂ,
    Continuous g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ MemLp g 2 v23814Haar ∧
    v23813L2 v23814Haar g ≤ 1 ∧
    v23813L2 v23814Haar (fun x => f x-g x) ≤ ε ∧
    (∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => ‖f (x:V23814Circle)-g (x:V23814Circle)‖) volume a b) ∧
    (1/16:ℝ)*(∫ x in (0:ℝ)..16, ‖f (x:V23814Circle)-g (x:V23814Circle)‖) ≤ ε

/-- Assemble convergence from the actual discrete and continuous perturbation
estimates. Bounded continuous density remains a separate obligation. -/
theorem v23819_cell_limit_of_density (f : V23814Circle → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:V23814Circle)) volume a b)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (hf2 : MemLp f 2 v23814Haar)
    (hfn : v23813L2 v23814Haar f ≤ 1) (hden : V23819BoundedDensity f) :
    Tendsto (fun n : ℕ => @v27RawCube (n+1) ⟨by omega⟩ (v23818Cells (n+1) f)) atTop
      (𝓝 (v2388Product v23814Haar (fun _ => f))) := by
  apply v2384_transfer_limit
  intro ε hε
  obtain ⟨g,hgc,hg1,hg2,hgn,hd2,hdint,hd1⟩ := hden ε hε
  refine ⟨v2388Product v23814Haar (fun _ => g),
    (fun n : ℕ => @v27RawCube (n+1) ⟨by omega⟩ (v23818Cells (n+1) g)),
    ?_, ?_, v23818_continuous_cell_limit g hgc hg1⟩
  · have h := v23813_mixed_difference v23814Haar (fun _ => f) (fun _ => g)
      (fun _ => hf2) (fun _ => hg2) 1 ε (by norm_num) hε.le
      (fun _ => hfn) (fun _ => hgn) (fun _ => hd2)
    simpa using h
  · apply Filter.Eventually.of_forall
    intro n
    letI : NeZero (16*(n+1)) := ⟨by omega⟩
    have hg : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => g (x:V23814Circle)) volume a b := by
      intro a b
      have hc : Continuous (fun x : ℝ => g (x:V23814Circle)) := by fun_prop
      exact hc.intervalIntegrable a b
    exact (v23819_cell_cube_diff (n+1) (by omega) f g hf hg hdint hf1 hg1).trans
      (mul_le_mul_of_nonneg_left hd1 (by norm_num))

end
end OpenAI086

#print axioms OpenAI086.v23819_cell_cube_diff
#print axioms OpenAI086.v23819_cell_limit_of_density
