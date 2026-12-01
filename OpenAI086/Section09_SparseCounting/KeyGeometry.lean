import OpenAI086.Section09_SparseCounting.CoverIndex

/-! V203: connect actual future pieces, ordered ranges, selected
translator tuples, and last-range tuple witnesses. The final simultaneous
three-role growth and slab assembly is not asserted here. -/
namespace OpenAI086

def v203FuturePair {J K : ℕ} (key : V150Key J K) (r : Fin 3) : Fin J × Fin K :=
  ![key.2.2.1,key.2.2.2.1,key.2.2.2.2] r

noncomputable def v203FuturePiece {J K : ℕ} (C : Fin J → Fin 4 → Fin K → Finset ℝ)
    (key : V150Key J K) (r : Fin 3) : Finset ℝ :=
  C (v203FuturePair key r).1 (v150Roles key.2.1 r) (v203FuturePair key r).2

/-- The same actual key fixes both the label membership and the strictly
later block, for each of the three selected core roles. -/
theorem v203_key_future_piece {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : V150Key J K) (s : ℤ) (a : V116Tuple)
    (ha : a ∈ (v202KeyData D C S key).tuples s) (r : Fin 3) :
    v150Roles key.2.1 r ∈ D.core ∧ key.1 < (v203FuturePair key r).1 ∧
      a (v150Roles key.2.1 r) ∈ v203FuturePiece C key r := by
  have h := (v202_key_membership D C S key s a ha).2
  have h' := h.2
  fin_cases r
  · simpa [v203FuturePair,v203FuturePiece] using h'.1
  · simpa [v203FuturePair,v203FuturePiece] using h'.2.1
  · simpa [v203FuturePair,v203FuturePiece] using h'.2.2

/-- Every actual anchor of a key is in its designated future cover piece. -/
theorem v203_key_anchor_subset {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : V150Key J K) (A : Finset ℤ) (r : Fin 3) :
    v136Anchors (v202KeyData D C S key) A (v150Roles key.2.1 r) ⊆ v203FuturePiece C key r := by
  intro x hx
  obtain ⟨s,hs,a,ha,he⟩ := (v136_anchor_mem _ _ _ _).mp hx
  rw [← he]
  exact (v203_key_future_piece D C S key s a ha r).2.2

/-- The third range produces the required factor Gamma between any
second-range and last-range scales in the large-mass branch. -/
theorem v203_large_middle_gap {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (H : V116SparseHypotheses D Cres gap) (C : Finset ℤ) (s t : ℤ) (δ ρ : ℝ)
    (hδ : 0 < δ) (hlarge : 344*δ*v116SparseLog D ≤ ρ)
    (hcount : ρ/(8*δ) ≤ (C.card:ℝ))
    (hst : t < s) (hmid : ∀ u ∈ C, t < u ∧ u < s) :
    v202Gamma D*D.radius t ≤ D.radius s := by
  obtain ⟨k,hΓ,hk,hell⟩ := v203_log_thinning D Cres gap H
  have hc := (div_le_iff₀ (show 0 < 8*δ by positivity)).mp hcount
  have hbig : 43*v116SparseLog D ≤ (C.card:ℝ) := by
    apply (mul_le_mul_right (show 0 < 8*δ by positivity)).mp
    nlinarith only [hc,hlarge]
  have hkc : k ≤ C.card := by
    have h : (k:ℝ) ≤ C.card := by linarith only [hk,hbig,show 0 ≤ (k:ℝ) by positivity]
    exact_mod_cast h
  exact v202_gap_from_middle D Cres gap H C s t k hst hmid (by omega) hΓ

/-- Every chosen translator scale and every distinct last-range tuple
has a witness in the actual tuple record. This construction retains the
scale witness for each last tuple, rather than counting it with multiplicity. -/
theorem v203_tuple_witnesses {d : ℕ} (D : V116ProgressionData d) (P Fsc : Finset ℤ)
    (hocc : ∀ s ∈ P, (D.tuples s).Nonempty) :
    ∃ (a : ℤ → V116Tuple) (F : Finset V116Tuple) (scale : V116Tuple → ℤ),
      (∀ s ∈ P, a s ∈ D.tuples s) ∧ F = Fsc.biUnion D.tuples ∧
      (∀ f ∈ F, scale f ∈ Fsc ∧ f ∈ D.tuples (scale f)) := by
  classical
  let a : ℤ → V116Tuple := fun s => if h : s ∈ P then Classical.choose (hocc s h) else fun _ => 0
  let F := Fsc.biUnion D.tuples
  have hw (f : V116Tuple) (hf : f ∈ F) : ∃ s ∈ Fsc, f ∈ D.tuples s := Finset.mem_biUnion.mp hf
  let scale : V116Tuple → ℤ := fun f => if h : f ∈ F then Classical.choose (hw f h) else 0
  refine ⟨a,F,scale,?_,rfl,?_⟩
  · intro s hs
    simpa [a,hs] using Classical.choose_spec (hocc s hs)
  · intro f hf
    simpa [scale,hf] using Classical.choose_spec (hw f hf)

/-- Future scales below a current last-range witness automatically have
the same factor gap from the selected translator. -/
theorem v203_future_radius_gap {d : ℕ} (D : V116ProgressionData d) (Cres gap α δ : ℝ)
    (H : V116SparseHypotheses D Cres gap) (b c : Fin (v117CountingBlocks D α δ).length)
    (hbc : b < c) (s t u : ℤ) (ht : t ∈ v203BlockSets D α δ b)
    (hu : u ∈ v203BlockSets D α δ c) (hgap : v202Gamma D*D.radius t ≤ D.radius s) :
    v202Gamma D*D.radius u ≤ D.radius s := by
  have hut := v203_indexed_order D α δ b c hbc t u ht hu
  have hr := v149_radius_gap D t u 0 H.radius_pos (by omega)
  have hr' : D.radius u ≤ D.radius t := by simpa using hr
  have hΓ : 0 ≤ v202Gamma D := by unfold v202Gamma; have hν := H.nu_ge; have hμ := H.mu_pos; positivity
  exact (mul_le_mul_of_nonneg_left hr' hΓ).trans hgap

end OpenAI086
