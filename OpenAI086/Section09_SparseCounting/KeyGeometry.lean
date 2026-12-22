import OpenAI086.Section09_SparseCounting.CoverIndex
import OpenAI086.Section09_SparseCounting.GeometryAccounting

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


/-! V204/V205: actual last-range mass and simultaneous growth witnesses. -/

/-- Each distinct tuple in a finite range occurs on at most L scales.
The bound uses the real tuple record and the pair-occurrence hypothesis. -/
theorem v204_distinct_tuple_mass {d : ℕ} (D : V116ProgressionData d)
    (Cres gap : ℝ) (H : V116SparseHypotheses D Cres gap)
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (S : Finset ℤ) (hS : S ⊆ D.scales) :
    v203ScaleMass D S ≤ D.L*((S.biUnion D.tuples).card:ℝ) := by
  classical
  let F := S.biUnion D.tuples
  have hs (s : ℤ) (hs : s ∈ S) : D.tuples s ⊆ F := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨s,hs,ha⟩
  have he (s : ℤ) (hs' : s ∈ S) : (D.count s:ℝ) =
      ∑ a ∈ F, if a ∈ D.tuples s then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hf : F.filter (fun a => a ∈ D.tuples s) = D.tuples s := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun ha => ⟨hs s hs' ha,ha⟩⟩
    rw [hf]
    simp [V116ProgressionData.count]
  have hocc (a : V116Tuple) : (S.filter (fun s => a ∈ D.tuples s)).card ≤
      (v116PairOccurrences D i j (a i) (a j)).card := by
    apply Finset.card_le_card
    intro s hs'
    obtain ⟨hss,ha⟩ := Finset.mem_filter.mp hs'
    exact Finset.mem_filter.mpr ⟨hS hss,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  unfold v203ScaleMass
  calc
    _ = ∑ s ∈ S, ∑ a ∈ F, if a ∈ D.tuples s then (1:ℝ) else 0 := Finset.sum_congr rfl he
    _ = ∑ a ∈ F, ∑ s ∈ S, if a ∈ D.tuples s then (1:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _a ∈ F, D.L := by
      apply Finset.sum_le_sum
      intro a _
      rw [← Finset.sum_filter]
      have h : ((S.filter (fun s => a ∈ D.tuples s)).card:ℝ) ≤ D.L :=
        (show ((S.filter (fun s => a ∈ D.tuples s)).card:ℝ) ≤
          (v116PairOccurrences D i j (a i) (a j)).card by exact_mod_cast hocc a).trans
          (H.pair_occurs i hi j hj hij (a i) (a j))
      simpa using h
    _ = _ := by simp [F,nsmul_eq_mul,mul_comm]

/-- The last-range distinct tuple cardinal required on manuscript p.84. -/
theorem v204_last_range_count {d : ℕ} (D : V116ProgressionData d)
    (Cres gap ρ : ℝ) (H : V116SparseHypotheses D Cres gap)
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (S : Finset ℤ) (hS : S ⊆ D.scales) (hm : ρ*D.M^2/8 ≤ v203ScaleMass D S) :
    ρ*D.M^2/(8*D.L) ≤ ((S.biUnion D.tuples).card:ℝ) := by
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one H.L_ge
  apply (div_le_iff₀ (show 0 < 8*D.L by positivity)).mpr
  have hb := hm.trans (v204_distinct_tuple_mass D Cres gap H i j hi hj hij S hS)
  nlinarith only [hb]

/-- In the full four-range split, every scale belongs to the occupied
current block, and each range is genuinely nonempty. -/
theorem v204_range_members {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : V150Key J K) (A B G F : Finset ℤ) (ρ δ : ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : A ∪ B ∪ G ∪ F = v203Occupied (v202KeyData D C S key) (S key.1))
    (hm : ∀ V ∈ [A,B,G,F], ρ/(8*δ) ≤ (V.card:ℝ)) :
    ∀ V ∈ [A,B,G,F], V ⊆ S key.1 ∧ V.Nonempty ∧
      ∀ s ∈ V, 0 < (v202KeyData D C S key).count s := by
  classical
  intro V hv
  have hsub : V ⊆ v203Occupied (v202KeyData D C S key) (S key.1) := by
    intro s hs
    rw [← hu]
    simp only [List.mem_cons,List.mem_nil_iff,false_or] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [hs]
  refine ⟨fun s hs => (Finset.mem_filter.mp (hsub hs)).1,?_,fun s hs => (Finset.mem_filter.mp (hsub hs)).2⟩
  exact Finset.card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < ρ/(8*δ)) (hm V hv)))

/-- Construct the quantitative growth witnesses for all three actual
future roles, with one common upper reserve. The cover witnesses must be
from the actual indexed cover family (V204). No growth oracle is assumed. -/
theorem v205_three_role_growth {d J K : ℕ} (D : V116ProgressionData d)
    (Cres gap h ρ R Rf : ℝ) (HD : V116SparseHypotheses D Cres gap)
    (hCres : 2000000 ≤ Cres) (hK : 1 ≤ (K:ℝ)) (hρ : 0 < ρ)
    (hR : 0 < R) (hh : 0 < h) (hRf : Rf ≤ R)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : V150Key J K) (A : Finset ℤ) (Ri : Fin 3 → ℝ)
    (hA : A ⊆ D.scales)
    (hanchor : ∀ s ∈ A, R ≤ D.radius s)
    (hm : ρ*D.M^2/8 ≤ v203ScaleMass (v202KeyData D C S key) A)
    (hrole : ∀ r : Fin 3, v150Roles key.2.1 r ∈ D.core)
    (hRi : ∀ r, 0 < Ri r ∧ Ri r ≤ Rf ∧ h ≤ D.ν*Ri r)
    (hcover : ∀ r : Fin 3, ∃ P : Finset ℝ, (P.card:ℝ) ≤ (K:ℝ)*D.M ∧
      v133Diff (v203FuturePiece C key r) ⊆
        v120Sumset P (v127PaperU D.zeta h (v202N D.B) (v202K h D.ν (Ri r)) 2)) :
    let E := v202KeyData D C S key
    let r0 := 16*(K:ℝ)*D.L/ρ
    ∃ (j0 : Fin 3 → ℤ) (X Y P2 : Fin 3 → Finset ℝ),
      ∀ u : Fin 3,
        0 ≤ j0 u ∧ 0 ≤ v202N D.B ∧ 0 ≤ v202K h D.ν (Ri u) ∧
        (((j0 u+j0 u)*v202N D.B:ℤ):ℝ) ≤ 13200*v202Dim d*D.B ∧
        h*(((j0 u+j0 u)*v202K h D.ν (Ri u):ℤ):ℝ) ≤ 6800*v202Dim d*D.ν*Rf ∧
        (X u).Nonempty ∧ Y u ⊆ X u ∧ ((X u).card:ℝ) ≤ E.M*((Y u).card:ℝ) ∧
        (∀ y ∈ Y u, ∀ z ∈ Y u, y-z ∈ v127PaperU E.zeta h
          (v202N D.B) (v202K h D.ν (Ri u)) (j0 u)) ∧
        ((v120Sumset (X u) ((v120IterSum (v203FuturePiece C key u) 3).image Neg.neg)).card:ℝ)
          ≤ r0^3*((X u).card:ℝ) ∧
        ((P2 u).card:ℝ) ≤ r0^2*D.M ∧
        v120IterSum (v203FuturePiece C key u) 2 ⊆ v120Sumset (P2 u)
          (v127PaperU E.zeta h (v202N D.B) (v202K h D.ν (Ri u)) (j0 u)) := by
  classical
  dsimp only
  let E := v202KeyData D C S key
  let r0 := 16*(K:ℝ)*D.L/ρ
  have HE : V116SparseHypotheses E Cres gap := v202_key_hypotheses D Cres gap HD C S key
  have hsingle (u : Fin 3) : ∃ (v : ℤ) (x y p : Finset ℝ),
        0 ≤ v ∧ 0 ≤ v202N D.B ∧ 0 ≤ v202K h D.ν (Ri u) ∧
        (((v+v)*v202N D.B:ℤ):ℝ) ≤ 13200*v202Dim d*D.B ∧
        h*(((v+v)*v202K h D.ν (Ri u):ℤ):ℝ) ≤ 6800*v202Dim d*D.ν*Rf ∧
        x.Nonempty ∧ y ⊆ x ∧ (x.card:ℝ) ≤ E.M*(y.card:ℝ) ∧
        (∀ a ∈ y, ∀ b ∈ y, a-b ∈ v127PaperU E.zeta h
          (v202N D.B) (v202K h D.ν (Ri u)) v) ∧
        ((v120Sumset x ((v120IterSum (v203FuturePiece C key u) 3).image Neg.neg)).card:ℝ)
          ≤ r0^3*(x.card:ℝ) ∧
        (p.card:ℝ) ≤ r0^2*D.M ∧
        v120IterSum (v203FuturePiece C key u) 2 ⊆ v120Sumset p
          (v127PaperU E.zeta h (v202N D.B) (v202K h D.ν (Ri u)) v) := by
    let w : Fin 3 := if u = 0 then 1 else 0
    have huw : u ≠ w := by
      dsimp [w]
      split_ifs with hu
      · subst u; decide
      · exact hu
    have hij : v150Roles key.2.1 u ≠ v150Roles key.2.1 w :=
      fun he => huw (v150_roles_injective key.2.1 he)
    obtain ⟨P,hP,hcov⟩ := hcover u
    exact v202_role_growth E Cres HE hCres A hA
      (v150Roles key.2.1 u) (v150Roles key.2.1 w) (hrole u) (hrole w) hij
      ρ (K:ℝ) R Rf (Ri u) h hρ hK hR (hRi u).1 (hRi u).2.1 hRf hh
      (hRi u).2.2 hanchor hm (v203FuturePiece C key u) P
      (v203_key_anchor_subset D C S key A u) hP hcov
  choose j0 X Y P2 hdata using hsingle
  exact ⟨j0,X,Y,P2,hdata⟩


/-- Actual four-range geometry, including the upper radius of every
future piece. The minimum last-range radius is a common upper bound
for all future radii, and a common lower bound for last-range witnesses. -/
theorem v205_key_scale_geometry {d J K : ℕ} (D : V116ProgressionData d)
    (Cres gap h δ ρ : ℝ) (HD : V116SparseHypotheses D Cres gap)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hh : 0 < h)
    (hlarge : 344*δ*v116SparseLog D ≤ ρ)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : V150Key J K) (A B G F : Finset ℤ)
    (hS : ∀ b, S b ⊆ D.scales)
    (horder : ∀ b c : Fin J, b < c → ∀ s ∈ S b, ∀ t ∈ S c, t < s)
    (hcover : ∀ b i k, (C b i k).Nonempty → (S b).Nonempty)
    (hsmall : ∀ b, h ≤ D.ν*v204BlockRadius D h (S b))
    (hu : A ∪ B ∪ G ∪ F = v203Occupied (v202KeyData D C S key) (S key.1))
    (hAB : ∀ s ∈ A, ∀ t ∈ B ∪ G ∪ F, t < s)
    (hBG : ∀ s ∈ B, ∀ t ∈ G ∪ F, t < s)
    (hGF : ∀ s ∈ G, ∀ t ∈ F, t < s)
    (hm : ∀ V ∈ [A,B,G,F], ρ/(8*δ) ≤ (V.card:ℝ)) :
    let E := v202KeyData D C S key
    let Ri := fun u : Fin 3 => v204BlockRadius D h (S (v203FuturePair key u).1)
    ∃ R Rf : ℝ, 0 < R ∧ 0 < Rf ∧ Rf ≤ R ∧
      (∀ V ∈ [A,B,G,F], V ⊆ E.scales) ∧
      (∀ s ∈ A, R ≤ D.radius s) ∧
      (∀ s ∈ B, D.radius s ≤ R) ∧
      (∀ s ∈ F, Rf ≤ D.radius s ∧ D.radius s ≤ R) ∧
      (∀ s ∈ B, ∀ t ∈ F, v202Gamma D*D.radius t ≤ D.radius s) ∧
      (∀ s ∈ B, v202Gamma D*Rf ≤ D.radius s) ∧
      (∀ u : Fin 3, v150Roles key.2.1 u ∈ D.core ∧
        0 < Ri u ∧ Ri u ≤ Rf ∧ h ≤ D.ν*Ri u) := by
  classical
  dsimp only
  let E := v202KeyData D C S key
  let Ri := fun u : Fin 3 => v204BlockRadius D h (S (v203FuturePair key u).1)
  have hranges := v204_range_members D C S key A B G F ρ δ hρ hδ hu hm
  have hA := hranges A (by simp)
  have hB := hranges B (by simp)
  have hG := hranges G (by simp)
  have hF := hranges F (by simp)
  let b := B.max' hB.2.1
  let f := F.min' hF.2.1
  have hb : b ∈ B := Finset.max'_mem B hB.2.1
  have hf : f ∈ F := Finset.min'_mem F hF.2.1
  let R := D.radius b
  let Rf := D.radius f
  have hR : 0 < R := v204_radius_pos D HD.radius_pos b
  have hRf : 0 < Rf := v204_radius_pos D HD.radius_pos f
  have hfb : f < b := hBG b hb f (by simp [hf])
  have hgap (s : ℤ) (hs : s ∈ B) (t : ℤ) (ht : t ∈ F) :
      v202Gamma D*D.radius t ≤ D.radius s := by
    exact v203_large_middle_gap D Cres gap HD G s t δ ρ hδ hlarge
      (hm G (by simp)) (hBG s hs t (by simp [ht]))
      (fun u hu' => ⟨hGF u hu' t ht,hBG s hs u (by simp [hu'])⟩)
  refine ⟨R,Rf,hR,hRf,v204_radius_mono D HD.radius_pos hfb.le,?_,?_,?_,?_,hgap,?_,?_⟩
  · intro V hv s hs
    exact hS key.1 ((hranges V hv).1 hs)
  · intro s hs
    exact v204_radius_mono D HD.radius_pos (hAB s hs b (by simp [hb])).le
  · intro s hs
    exact v204_radius_mono D HD.radius_pos (Finset.le_max' B s hs)
  · intro s hs
    exact ⟨v204_radius_mono D HD.radius_pos (Finset.min'_le F s hs),
      v204_radius_mono D HD.radius_pos (hBG b hb s (by simp [hs])).le⟩
  · intro s hs
    exact hgap s hs f hf
  · intro u
    obtain ⟨s,hs⟩ := hA.2.1
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (hA.2.2 s hs)
    obtain ⟨hi,hfuture,hamem⟩ := v203_key_future_piece D C S key s a ha u
    let c := (v203FuturePair key u).1
    let k := (v203FuturePair key u).2
    have hn : (S c).Nonempty := hcover c (v150Roles key.2.1 u) k ⟨_,hamem⟩
    obtain ⟨t,ht,he⟩ := v204_block_radius_witness D h (S c) hn
    have htf : t < f := horder key.1 c hfuture f (hF.1 hf) t ht
    refine ⟨hi,?_,?_,hsmall c⟩
    · change 0 < v204BlockRadius D h (S c)
      rw [he]
      exact v204_radius_pos D HD.radius_pos t
    · change v204BlockRadius D h (S c) ≤ Rf
      rw [he]
      exact v204_radius_mono D HD.radius_pos htf.le


/-- V206: discharge the actual slab-count premises for a large key using
four ranges, chosen translator tuples, and all three growth witnesses.
The lower bound rho >= 344 delta ell is the manuscript's large branch. -/
theorem v206_large_key_count {d J K : ℕ} (D : V116ProgressionData d)
    (Cres h δ ρ : ℝ) (HD : V116SparseHypotheses D Cres 50)
    (hCres : 2000000 ≤ Cres) (hK : 1 ≤ (K:ℝ)) (hh : 0 < h)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hlarge : 344*δ*v116SparseLog D ≤ ρ)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : V150Key J K) (hS : ∀ b, S b ⊆ D.scales)
    (horder : ∀ b c : Fin J, b < c → ∀ s ∈ S b, ∀ t ∈ S c, t < s)
    (hcap : ∀ s ∈ S key.1, (D.count s:ℝ) ≤ δ*D.M^2)
    (hmass : v200KeyMass D C S key = ρ*D.M^2)
    (hcover : ∀ b i k, (C b i k).Nonempty → (S b).Nonempty)
    (hsmall : ∀ b, h ≤ D.ν*v204BlockRadius D h (S b))
    (hdiff : ∀ b i k, ∃ P : Finset ℝ, (P.card:ℝ) ≤ (K:ℝ)*D.M ∧
      v133Diff (C b i k) ⊆ v120Sumset P (v127PaperU D.zeta h (v202N D.B)
        (v202K h D.ν (v204BlockRadius D h (S b))) 2)) :
    ρ ≤ max 1 ((8*16^7)/((1/344:ℝ)^2))*v116SparseLog D*(K:ℝ)*D.L*δ^(1/10:ℝ) := by
  classical
  let E := v202KeyData D C S key
  let Ri := fun u : Fin 3 => v204BlockRadius D h (S (v203FuturePair key u).1)
  let i := v150Roles key.2.1 0
  let j := v150Roles key.2.1 1
  let k := v150Roles key.2.1 2
  let l := key.2.1
  have HE : V116SparseHypotheses E Cres 50 := v202_key_hypotheses D Cres 50 HD C S key
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one HD.M_ge
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one HD.L_ge
  obtain ⟨_,_,_,hell⟩ := v203_log_thinning D Cres 50 HD
  have hlarge' : 8*δ ≤ ρ := by
    have he := mul_le_mul_of_nonneg_left hell (show 0 ≤ 344*δ by positivity)
    nlinarith only [he,hlarge,hδ]
  obtain ⟨A,B,G,Fsc,hu,hAB,hBG,hGF,hm⟩ :=
    v203_key_ranges D C S key δ ρ hδ hρ hM hcap hmass hlarge'
  have hranges := v204_range_members D C S key A B G Fsc ρ δ hρ hδ hu
    (fun V hv => (hm V hv).2)
  obtain ⟨R,Rf,hR,hRf,hRfR,hsub,hanchor,hupperB,hupperF,hgap,hfuture,hRi⟩ :=
    v205_key_scale_geometry D Cres 50 h δ ρ HD hδ hρ hh hlarge C S key A B G Fsc
      hS horder hcover hsmall hu hAB hBG hGF (fun V hv => (hm V hv).2)
  obtain ⟨P,hPB,hPn,hocc,hsep,hPcount⟩ := v203_actual_translators E Cres 50 HE B δ ρ hδ hρ
    (hranges B (by simp)).2.2 (hm B (by simp)).2
  obtain ⟨a,F,scale,ha,hFeq,hFsc⟩ := v203_tuple_witnesses E P Fsc hocc
  have hi : i ∈ E.core := (hRi 0).1
  have hj : j ∈ E.core := (hRi 1).1
  have hk : k ∈ E.core := (hRi 2).1
  have hij : i ≠ j := fun he => (by decide : (0:Fin 3) ≠ 1) (v150_roles_injective l he)
  have hik : i ≠ k := fun he => (by decide : (0:Fin 3) ≠ 2) (v150_roles_injective l he)
  have hjk : j ≠ k := fun he => (by decide : (1:Fin 3) ≠ 2) (v150_roles_injective l he)
  have hT : ({i,j,k}:Finset V116Role) ⊆ E.core := by
    intro u hu'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu'
    rcases hu' with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  have hl : l ∉ ({i,j,k}:Finset V116Role) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨Ne.symm (v150_roles_ne l 0),Ne.symm (v150_roles_ne l 1),Ne.symm (v150_roles_ne l 2)⟩
  have hAs : A ⊆ E.scales := hsub A (by simp)
  have hBs : B ⊆ E.scales := hsub B (by simp)
  have hFs : Fsc ⊆ E.scales := hsub Fsc (by simp)
  have hdiff' (u : Fin 3) : ∃ Q : Finset ℝ, (Q.card:ℝ) ≤ (K:ℝ)*D.M ∧
      v133Diff (v203FuturePiece C key u) ⊆ v120Sumset Q
        (v127PaperU D.zeta h (v202N D.B) (v202K h D.ν (Ri u)) 2) :=
    hdiff (v203FuturePair key u).1 (v150Roles l u) (v203FuturePair key u).2
  obtain ⟨j0,X,Y,P2,hgrowth⟩ := v205_three_role_growth D Cres 50 h ρ R Rf HD hCres hK hρ hR hh hRfR
    C S key A Ri hAs hanchor (hm A (by simp)).1 (fun u => (hRi u).1) (fun u => (hRi u).2) hdiff'
  let index : V116Role → Fin 3 := fun u => if u = i then 0 else if u = j then 1 else 2
  have hidxi : index i = 0 := by simp [index]
  have hidxj : index j = 1 := by simp [index,Ne.symm hij]
  have hidxk : index k = 2 := by simp [index,Ne.symm hik,Ne.symm hjk]
  let N : V116Role → ℤ := fun _ => v202N D.B
  let W : V116Role → ℤ := fun u => v202K h D.ν (Ri (index u))
  let Q : V116Role → ℤ := fun u => j0 (index u)
  have hN0 (u : V116Role) : 0 ≤ N u := (hgrowth (index u)).2.1
  have hW0 (u : V116Role) : 0 ≤ W u := (hgrowth (index u)).2.2.1
  have hQ0 (u : V116Role) : 0 ≤ Q u := (hgrowth (index u)).1
  have hn (u : V116Role) : (((Q u+Q u)*N u:ℤ):ℝ) ≤ 13200*v202Dim d*E.B :=
    (hgrowth (index u)).2.2.2.1
  have hw (u : V116Role) : h*(((Q u+Q u)*W u:ℤ):ℝ) ≤ 6800*v202Dim d*E.ν*Rf :=
    (hgrowth (index u)).2.2.2.2.1
  have hmem (s : ℤ) (t : V116Tuple) (ht : t ∈ E.tuples s) :
      t i ∈ v203FuturePiece C key 0 ∧ t j ∈ v203FuturePiece C key 1 ∧ t k ∈ v203FuturePiece C key 2 :=
    ⟨(v203_key_future_piece D C S key s t ht 0).2.2,
      (v203_key_future_piece D C S key s t ht 1).2.2,
      (v203_key_future_piece D C S key s t ht 2).2.2⟩
  have hdata0 := (hgrowth 0).2.2.2.2.2
  have hdata1 := (hgrowth 1).2.2.2.2.2
  have hdata2 := (hgrowth 2).2.2.2.2.2
  have hcov0 : v120IterSum (v203FuturePiece C key 0) 2 ⊆
      v120Sumset (P2 0) (v127PaperU E.zeta h (N i) (W i) (Q i)) := by
    simpa only [N,W,Q,hidxi] using hdata0.2.2.2.2.2.2
  have hcov1 : v120IterSum (v203FuturePiece C key 1) 2 ⊆
      v120Sumset (P2 1) (v127PaperU E.zeta h (N j) (W j) (Q j)) := by
    simpa only [N,W,Q,hidxj] using hdata1.2.2.2.2.2.2
  have hYdiff : ∀ y ∈ Y 2, ∀ z ∈ Y 2, y-z ∈ v127PaperU E.zeta h (N k) (W k) (Q k) := by
    simpa only [N,W,Q,hidxk] using hdata2.2.2.2.1
  let r := 16*(K:ℝ)*D.L/ρ
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hanchorCount := v136_anchor_count E Cres HE k i hk hi (Ne.symm hik) A hAs ρ (hm A (by simp)).1
  have hcnt := v202_count_actual_combination E Cres HE hCres i j k l hij hik hjk hT hl
    A P F a scale hAs (hPB.trans hBs) hPn ha
    (fun f hf => hFs (hFsc f hf).1) (fun f hf => (hFsc f hf).2)
    R Rf h ρ r (1/8:ℝ) hR hRf hRfR hh.le hρ hr (by norm_num)
    hanchor (fun s hs => hupperB s (hPB hs))
    (fun f hf => (hupperF (scale f) (hFsc f hf).1).2)
    (fun f hf => (hupperF (scale f) (hFsc f hf).1).1)
    hsep (fun s hs f hf => hgap s (hPB hs) (scale f) (hFsc f hf).1)
    (fun s hs => hfuture s (hPB hs)) N W Q hN0 hW0 hQ0 (fun u _ => hn u) (fun u _ => hw u)
    (v203FuturePiece C key 0) (v203FuturePiece C key 1) (v203FuturePiece C key 2) (P2 0) (P2 1) (X 2) (Y 2)
    (fun s hs => hmem s (a s) (ha s hs)) (fun f hf => hmem (scale f) f (hFsc f hf).2)
    hdata0.2.2.2.2.2.1 hdata1.2.2.2.2.2.1 hcov0 hcov1
    hdata2.1 hdata2.2.1 hdata2.2.2.1 hYdiff hdata2.2.2.2.1
    (v203_key_anchor_subset D C S key A 2) (by convert hanchorCount using 1 <;> ring)
  have hFcount := v204_last_range_count E Cres 50 ρ HE i j hi hj hij Fsc hFs (hm Fsc (by simp)).1
  rw [← hFeq] at hFcount
  have hq : (1/344:ℝ)*ρ/(δ*v116SparseLog D) ≤ (P.card:ℝ) := by
    convert hPcount using 1 <;> field_simp [hδ.ne',show v116SparseLog D ≠ 0 by linarith] <;> ring
  have hF' : (1/344:ℝ)*ρ*D.M^2/D.L ≤ (F.card:ℝ) := by
    apply le_trans _ hFcount
    apply (div_le_div_iff₀ hL (show 0 < 8*D.L by positivity)).mpr
    have hnon : 0 ≤ ρ*D.M^2*D.L := by positivity
    nlinarith only [hnon]
  exact v202_linear_from_count ρ δ (v116SparseLog D) D.L (K:ℝ) D.M (1/344:ℝ)
    (P.card:ℝ) (F.card:ℝ) hρ hδ hell HD.L_ge hK hM (by norm_num) hq hF' hcnt


noncomputable def v206KeyConstant : ℝ := max 344 (max 1 ((8*16^7)/((1/344:ℝ)^2)))

/-- Combine the small and large cases of the actual future key. -/
theorem v206_key_bound {d J K : ℕ} (D : V116ProgressionData d)
    (Cres h δ : ℝ) (HD : V116SparseHypotheses D Cres 50)
    (hCres : 2000000 ≤ Cres) (hK : 1 ≤ (K:ℝ)) (hh : 0 < h)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : V150Key J K) (hS : ∀ b, S b ⊆ D.scales)
    (horder : ∀ b c : Fin J, b < c → ∀ s ∈ S b, ∀ t ∈ S c, t < s)
    (hcap : ∀ s ∈ S key.1, (D.count s:ℝ) ≤ δ*D.M^2)
    (hcover : ∀ b i k, (C b i k).Nonempty → (S b).Nonempty)
    (hsmall : ∀ b, h ≤ D.ν*v204BlockRadius D h (S b))
    (hdiff : ∀ b i k, ∃ P : Finset ℝ, (P.card:ℝ) ≤ (K:ℝ)*D.M ∧
      v133Diff (C b i k) ⊆ v120Sumset P (v127PaperU D.zeta h (v202N D.B)
        (v202K h D.ν (v204BlockRadius D h (S b))) 2)) :
    v200KeyMass D C S key/D.M^2 ≤ v206KeyConstant*v116SparseLog D*(K:ℝ)*D.L*δ^(1/10:ℝ) := by
  classical
  let ρ := v200KeyMass D C S key/D.M^2
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one HD.M_ge
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one HD.L_ge
  have hρ0 : 0 ≤ ρ := by dsimp [ρ,v200KeyMass]; positivity
  have hm : v200KeyMass D C S key = ρ*D.M^2 := by
    dsimp [ρ]
    field_simp [hM.ne']
  obtain ⟨_,_,_,hell⟩ := v203_log_thinning D Cres 50 HD
  have hC : 344 ≤ v206KeyConstant := le_max_left _ _
  have hc' : max 1 ((8*16^7)/((1/344:ℝ)^2)) ≤ v206KeyConstant := le_max_right _ _
  have hC0 : 0 ≤ v206KeyConstant := by linarith only [hC]
  have hell0 : 0 ≤ v116SparseLog D := by linarith only [hell]
  have hpow : δ ≤ δ^(1/10:ℝ) := by
    simpa only [Real.rpow_one] using v53_small_base_power δ (1/10) 1 hδ hδ1 (by norm_num)
  have hKL : 1 ≤ (K:ℝ)*D.L := by
    have he := mul_le_mul hK HD.L_ge (by norm_num : (0:ℝ) ≤ 1) (by linarith)
    simpa using he
  change ρ ≤ _
  by_cases hlarge : 344*δ*v116SparseLog D ≤ ρ
  · have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hlarge
    have hg := v206_large_key_count D Cres h δ ρ HD hCres hK hh hδ hρ hlarge C S key hS horder hcap hm hcover hsmall hdiff
    calc
      _ ≤ _ := hg
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_right hc' (show 0 ≤ v116SparseLog D*(K:ℝ)*D.L*δ^(1/10:ℝ) by positivity)
        nlinarith only [he]
  · have h1 : ρ ≤ 344*v116SparseLog D*δ := by nlinarith only [le_of_not_ge hlarge]
    calc
      _ ≤ _ := h1
      _ ≤ v206KeyConstant*v116SparseLog D*δ^(1/10:ℝ) := by
        have he := mul_le_mul (mul_le_mul_of_nonneg_right hC (show 0 ≤ v116SparseLog D by linarith)) hpow hδ.le
          (show 0 ≤ v206KeyConstant*v116SparseLog D by positivity)
        exact he
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_left hKL (show 0 ≤ v206KeyConstant*v116SparseLog D*δ^(1/10:ℝ) by positivity)
        nlinarith only [he]

/-- Exact key-count cardinality, not a supplied abstract cardinality. -/
theorem v207_key_card (J K : ℕ) :
    ((Fintype.card (V150Key J K)):ℝ) = 4*(J:ℝ)^4*(K:ℝ)^3 := by
  simp [V150Key,Fintype.card_prod,Nat.cast_mul]
  <;> ring

noncomputable def v207GeometryConstant : ℝ := 4*v206KeyConstant*3^4*20480001^4

/-- V207: global mass accounting for the rounded actual data. All
indexed cover families and key estimates are constructed internally. -/
theorem v207_rounded_geometry {d : ℕ} (D : V116ProgressionData d)
    (Cres h α κ δ : ℝ) (HD : V116SparseHypotheses D Cres)
    (hCres : 8000000 ≤ Cres) (G : V147GridBudget D h)
    (hα : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδα : δ ≤ α/2) :
    let E := v147GridData D h
    (∑ s ∈ v117SparseScales E δ, (E.count s:ℝ))/E.M^2 ≤
      12*(E.L*κ/α)+6*Real.sqrt (E.L*α)+
      v207GeometryConstant*v116SparseLog E*E.L^29/(α^4*κ^24)*δ^(1/10:ℝ) := by
  classical
  dsimp only
  let E := v147GridData D h
  let J := (v117CountingBlocks E α δ).length
  let K := v203CoverBudget D.L κ
  let S : Fin J → Finset ℤ := v203BlockSets E α δ
  have hres : 0 < Cres := by linarith
  have HE : V116SparseHypotheses E (Cres/4) 50 := v147_grid_hypotheses D Cres h HD hres G
  have hM : 0 < E.M := lt_of_lt_of_le zero_lt_one HE.M_ge
  have hda : δ ≤ α := by linarith
  have hsparse (b : Fin J) := (v203_indexed_block_cap E α δ hda b).1
  have hS (b : Fin J) : S b ⊆ E.scales := fun s hs => (Finset.mem_filter.mp (hsparse b hs)).1
  have horder (b c : Fin J) (hbc : b < c) (s : ℤ) (hs : s ∈ S b) (t : ℤ) (ht : t ∈ S c) : t < s :=
    v203_indexed_order E α δ b c hbc s t hs ht
  obtain ⟨C,hcov,hne,hresid⟩ := v204_all_block_covers D Cres h κ HD hres G hκ hκ1 S hS
  obtain ⟨hK1,_,_,hKmax⟩ := v203_cover_budget_bounds D.L κ HD.L_ge hκ hκ1
  have hsmall (b : Fin J) : h ≤ E.ν*v204BlockRadius E h (S b) :=
    (v204_block_radius_bounds D Cres h HD G (S b) (hS b)).2.2
  have hkey (key : V150Key J K) : v200KeyMass E C S key/E.M^2 ≤
      v206KeyConstant*v116SparseLog E*(K:ℝ)*E.L*δ^(1/10:ℝ) :=
    v206_key_bound E (Cres/4) h δ HE (by linarith) hK1 G.positive hδ hδ1 C S key hS horder
      (fun s hs => (Finset.mem_filter.mp (hsparse key.1 hs)).2)
      (fun b i k hn => (hne b i k hn).1) hsmall (fun b i k => (hcov b i k).2)
  have hcore : 1 < E.core.card := by rcases HE.core_card with h | h <;> omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcore
  have hJcap : (J:ℝ) ≤ 3*E.L/α := v203_counting_block_budget E (Cres/4) 50 α δ HE hα hα1 hδα i j hi hj hij
  have hOwn (b : Fin J) (u : Fin 4) (_hu : u ∈ E.core) : v150Own C b u ⊆ E.labels u := by
    intro x hx
    obtain ⟨k,hk⟩ := (v150_own_mem C b u x).mp hx
    exact (hcov b u k).1 hk
  have ht := v200_total_mass E (Cres/4) 50 α κ HE hα.le hκ.le C S hS
    (fun b c hbc => v203_indexed_disjoint E α δ b c hbc) hOwn
    (fun b => (v203_indexed_block_cap E α δ hda b).2) hresid
  rw [v203_indexed_mass E α δ hda] at ht
  let mass := (∑ s ∈ v117SparseScales E δ, (E.count s:ℝ))/E.M^2
  let ρ := fun key : V150Key J K => v200KeyMass E C S key/E.M^2
  have hm : mass ≤ 4*(J:ℝ)*κ+6*Real.sqrt (E.L*α)+∑ key : V150Key J K, ρ key := by
    dsimp [mass,ρ]
    apply (div_le_iff₀ (show 0 < E.M^2 by positivity)).mpr
    rw [add_mul,add_mul,Finset.sum_mul]
    have he (key : V150Key J K) : v200KeyMass E C S key/E.M^2*E.M^2 = v200KeyMass E C S key := by
      field_simp [hM.ne']
    simp only [he]
    exact ht
  have hkcard : ((Finset.univ : Finset (V150Key J K)).card:ℝ) ≤ 4*(J:ℝ)^4*(K:ℝ)^3 := by
    simpa only [Finset.card_univ] using (v207_key_card J K).le
  have hc0 : 0 ≤ v206KeyConstant := le_trans (by norm_num) (le_max_left _ _)
  have hell := (v203_log_thinning E (Cres/4) 50 HE)
  obtain ⟨_,_,_,he1⟩ := hell
  have hg := v130_geometry_accounting (Finset.univ : Finset (V150Key J K)) ρ mass E.L (v116SparseLog E)
    α κ δ (J:ℝ) (K:ℝ) 3 20480001 v206KeyConstant HE.L_ge he1 hα hκ hδ
    (by positivity) (by positivity) (by norm_num) (by norm_num) hc0 hJcap hKmax hkcard (fun key _ => hkey key) hm
  convert hg using 1 <;> ring


/-- Rounding relaxes μ and ν by factors of two; this costs at most
three in the logarithmic factor and is independent of the dimension. -/
theorem v208_grid_log_bound {d : ℕ} (D : V116ProgressionData d)
    (Cres h : ℝ) (HD : V116SparseHypotheses D Cres) :
    v116SparseLog (v147GridData D h) ≤ 3*v116SparseLog D := by
  let x := ((d:ℝ)+1)^2*D.ν/D.μ
  have hx : 0 ≤ x := by dsimp [x]; have hn := HD.nu_ge; have hm := HD.mu_pos; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxpos : 0 < 2+x := by linarith
  have he : v116SparseLog (v147GridData D h) = 1+Real.log (2+4*x)/Real.log 2 := by
    unfold v116SparseLog
    change 1+Real.log (2+((d:ℝ)+1)^2*(2*D.ν)/(D.μ/2))/Real.log 2 = _
    have hx' : ((d:ℝ)+1)^2*(2*D.ν)/(D.μ/2) = 4*x := by
      dsimp [x]
      field_simp [HD.mu_pos.ne'] <;> ring
    rw [hx']
  have hd : v116SparseLog D = 1+Real.log (2+x)/Real.log 2 := rfl
  have hlog : Real.log (2+4*x) ≤ Real.log (4*(2+x)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hxpos.ne'] at hlog
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  rw [h4] at hlog
  have hh : Real.log (2+4*x)/Real.log 2 ≤ 2+Real.log (2+x)/Real.log 2 := by
    apply (div_le_iff₀ hl).mpr
    have hcancel := div_mul_cancel₀ (Real.log (2+x)) hl.ne'
    nlinarith only [hlog,hcancel]
  have hnon : 0 ≤ Real.log (2+x)/Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) hl.le
  rw [he,hd]
  linarith only [hh,hnon]

/-- Return to the unrounded progression record. The exact sparse mass
is preserved, and the only changed factor is the controlled logarithm. -/
theorem v208_original_geometry {d : ℕ} (D : V116ProgressionData d)
    (Cres α κ δ : ℝ) (HD : V116SparseHypotheses D Cres)
    (hCres : 8000000 ≤ Cres)
    (hα : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδα : δ ≤ α/2) :
    (∑ s ∈ v117SparseScales D δ, (D.count s:ℝ))/D.M^2 ≤
      12*(D.L*κ/α)+6*Real.sqrt (D.L*α)+
      3*v207GeometryConstant*v116SparseLog D*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ) := by
  classical
  obtain ⟨h,G⟩ := v147_grid_exists D Cres HD (by linarith)
  let E := v147GridData D h
  have hm : (∑ s ∈ v117SparseScales E δ, (E.count s:ℝ)) =
      ∑ s ∈ v117SparseScales D δ, (D.count s:ℝ) :=
    v132_sparse_mass_preserved D Cres h δ HD (fun i hi =>
      v132_round_injective (D.labels i) h G.positive (G.injective_margin i hi))
  have hg := v207_rounded_geometry D Cres h α κ δ HD hCres G hα hα1 hκ hκ1 hδ hδ1 hδα
  change (∑ s ∈ v117SparseScales E δ, (E.count s:ℝ))/D.M^2 ≤
    12*(D.L*κ/α)+6*Real.sqrt (D.L*α)+
    v207GeometryConstant*v116SparseLog E*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ) at hg
  rw [hm] at hg
  have hlog := v208_grid_log_bound D Cres h HD
  have hC : 0 ≤ v207GeometryConstant := by
    unfold v207GeometryConstant v206KeyConstant
    positivity
  have hL : 0 ≤ D.L := by linarith [HD.L_ge]
  have hfac : 0 ≤ v207GeometryConstant*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ) := by positivity
  apply hg.trans
  have hprod := mul_le_mul_of_nonneg_left hlog hfac
  calc
    _ = 12*(D.L*κ/α)+6*Real.sqrt (D.L*α)+
        (v207GeometryConstant*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ))*v116SparseLog E := by ring
    _ ≤ 12*(D.L*κ/α)+6*Real.sqrt (D.L*α)+
        (v207GeometryConstant*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ))*(3*v116SparseLog D) :=
      add_le_add_right hprod _
    _ = _ := by ring

/-- Candidate proof of the exact V131 uniform geometric goal. No new
mathematical premise is introduced. Kernel elaboration is still required. -/
theorem v208_uniform_geometry_candidate : V131UniformGeometryGoal := by
  classical
  let C := max 12 (max 6 (3*v207GeometryConstant))
  have hC0 : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨8000000,C,1/4,by norm_num,hC0,by norm_num,by norm_num,?_⟩
  intro d D HD δ hδ hδ0
  let α := δ^(1/1040:ℝ)
  let κ := α*α
  have hδ1 : δ ≤ 1 := by linarith
  have hα : 0 < α := Real.rpow_pos_of_pos hδ _
  have hα1 : α ≤ 1 := by
    dsimp [α]
    simpa only [Real.rpow_zero] using v53_small_base_power δ 0 (1/1040) hδ hδ1 (by norm_num)
  have hκ : 0 < κ := mul_pos hα hα
  have hκ1 : κ ≤ 1 := by
    dsimp [κ]
    nlinarith only [mul_le_mul hα1 hα1 hα.le (by norm_num : (0:ℝ) ≤ 1)]
  have hroot : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hroot2 := Real.sq_sqrt hδ.le
  have hrootle : Real.sqrt δ ≤ 1/2 := by
    by_contra! hn
    nlinarith only [hroot2,hδ0,mul_pos (sub_pos.mpr hn) (show 0 < Real.sqrt δ+1/2 by linarith)]
  have hrootα : Real.sqrt δ ≤ α := by
    rw [Real.sqrt_eq_rpow]
    exact v53_small_base_power δ (1/1040) (1/2) hδ hδ1 (by norm_num)
  have hδα : δ ≤ α/2 := by
    have hp := mul_le_mul_of_nonneg_left hrootle hroot.le
    nlinarith only [hp,hroot2,hrootα]
  have hg := v208_original_geometry D 8000000 α κ δ HD (by norm_num) hα hα1 hκ hκ1 hδ hδ1 hδα
  change (∑ s ∈ v117SparseScales D δ, (D.count s:ℝ))/D.M^2 ≤
    C*(D.L*κ/α+Real.sqrt (D.L*α)+v116SparseLog D*D.L^29*α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ))
  have hL : 0 ≤ D.L := by linarith [HD.L_ge]
  have hell : 0 ≤ v116SparseLog D := le_trans (by norm_num) (v122_sparse_log_ge_one D 8000000 HD)
  have hc12 : 12 ≤ C := le_max_left _ _
  have hc6 : 6 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcG : 3*v207GeometryConstant ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have he : α^(-4:ℝ)*κ^(-24:ℝ) = 1/(α^4*κ^24) := by
    rw [show (-4:ℝ) = -(4:ℝ) by norm_num,show (-24:ℝ) = -(24:ℝ) by norm_num,
      Real.rpow_neg hα.le,Real.rpow_neg hκ.le]
    norm_num [Real.rpow_natCast] <;> field_simp [hα.ne',hκ.ne'] <;> ring
  apply hg.trans
  rw [he]
  have h1 := mul_le_mul_of_nonneg_right hc12 (show 0 ≤ D.L*κ/α by positivity)
  have h2 := mul_le_mul_of_nonneg_right hc6 (Real.sqrt_nonneg (D.L*α))
  have h3 := mul_le_mul_of_nonneg_right hcG (show 0 ≤ v116SparseLog D*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ) by positivity)
  calc
    _ ≤ C*(D.L*κ/α)+C*Real.sqrt (D.L*α)+C*(v116SparseLog D*D.L^29/(α^4*κ^24)*δ^(1/10:ℝ)) := by
      have ht := add_le_add (add_le_add h1 h2) h3
      convert ht using 1 <;> ring
    _ = _ := by ring

/-- Full Lemma 9.1 statement candidate, with no external counting premise.
This is not a kernel certificate, and does not assert Theorem 1.1. -/
theorem v208_sparse_mass_candidate : V116SparseMassGoal :=
  v131_sparse_from_uniform_geometry v208_uniform_geometry_candidate

end OpenAI086
