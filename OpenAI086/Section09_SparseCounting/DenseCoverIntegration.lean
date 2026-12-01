import OpenAI086.Section09_SparseCounting.GeometryAccounting

/-! V133–V134: integrate actual residual graph density, color words,
maximal difference packing and residual-label removal. The resulting
covers use real neighborhoods; their finite-grid transport is separate. -/
namespace OpenAI086

variable {gap : ℝ}

noncomputable def v133Diff (A : Finset ℝ) : Finset ℝ :=
  v120Sumset A (A.image Neg.neg)

/-- Extract a large covered subset of the actual residual labels. -/
theorem v133_residual_cover {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i j k l : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (R : Finset ℝ) (κ r : ℝ) (hκ : 0 < κ) (hr : 0 ≤ r)
    (hR : ∀ s ∈ S, D.radius s ≤ r)
    (hm : κ*D.M^2 ≤ ∑ s ∈ S, ((v124Restrict D (fun _ a => a i ∈ R)).count s:ℝ)) :
    ∃ A P : Finset ℝ, P ⊆ v133Diff A ∧ A ⊆ R ∧ (κ/D.L)*D.M/5 ≤ (A.card:ℝ) ∧
      (P.card:ℝ) ≤ D.M^4/((κ/D.L)^5*D.M^3/(8*1600^2)) ∧
      (∀ x ∈ v133Diff A, ∃ y ∈ P, ∃ u ∈ v118Neighborhood D.zeta (24*D.B) (4*D.ν*r),
        ∃ v ∈ v118Neighborhood D.zeta (24*D.B) (4*D.ν*r), x-y=u-v) := by
  classical
  let E := v124Restrict D (fun _ a => a i ∈ R)
  let HE := v124_restrict_hypotheses D Cres H (fun _ a => a i ∈ R)
  let η := κ/D.L
  have hη : 0 < η := div_pos hκ (lt_of_lt_of_le zero_lt_one H.L_ge)
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one H.M_ge
  let G := v117BlockGraph E Cres HE S hS i j k hi hj hk hik hjk
  have hd := v124_residual_density D Cres H S hS i j hi hj hij R κ hm
  rw [v124_edge_matrix_mass E Cres HE S hS i j k hi hj hk hik hjk] at hd
  obtain ⟨U,hU,hpaths⟩ := v118_actual_dense_paths E Cres HE S hS i j k hi hj hk hik hjk η hη hd
  let A : Finset ℝ := U.image Subtype.val
  let W₀ := fun (u w : {x : ℝ // x ∈ E.labels i}) =>
    (v40Walks G u w).image (v40WalkColors G u w)
  let c0 : ℝ := η^5*D.M^3/(8*1600^2)
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hA : A ⊆ R := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    have hp : 0 < ((W₀ u u).card:ℝ) := hc0.trans_le (hpaths u hu u hu)
    have hn : (W₀ u u).Nonempty := Finset.card_pos.mp (by exact_mod_cast hp)
    obtain ⟨c,hc⟩ := hn
    obtain ⟨p,hp,_⟩ := Finset.mem_image.mp hc
    have hwalk := (Finset.mem_filter.mp (show p ∈ v40Walks G u u from hp)).2
    obtain ⟨s,hs,a,ha,hei,_⟩ := hwalk.1
    rw [← hei]
    exact ((v124_restrict_mem D _ s a).mp ha).2
  have hAc : A.card = U.card := Finset.card_image_iff.mpr (fun a _ b _ he => Subtype.ext he)
  have hends : ∀ x ∈ v133Diff A, ∃ u ∈ U, ∃ w ∈ U, x=u.val-w.val := by
    intro x hx
    obtain ⟨a,ha,b,hb,he⟩ := (v120_mem_sumset A (A.image Neg.neg) x).mp hx
    obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp ha
    obtain ⟨z,hz,hez⟩ := Finset.mem_image.mp hb
    obtain ⟨w,hw,hew⟩ := Finset.mem_image.mp hz
    exact ⟨u,hu,w,hw,by linarith⟩
  let T := (D.labels k).product ((D.labels k).product ((D.labels k).product (D.labels k)))
  let q : ℝ × ℝ × ℝ × ℝ → ℝ := fun c =>
    -(((k.val:ℝ)-(l.val:ℝ))*(c.1-c.2.1+c.2.2.1-c.2.2.2)/((i.val:ℝ)-(l.val:ℝ)))
  let N := v118Neighborhood D.zeta (24*D.B) (4*D.ν*r)
  -- Define all admissible color words directly, not an arbitrary witness oracle.
  let W : ℝ → Finset (ℝ × ℝ × ℝ × ℝ) := fun x => T.filter (fun c => x-q c ∈ N)
  have hword (u w : {x : ℝ // x ∈ E.labels i}) (c : ℝ × ℝ × ℝ × ℝ)
      (hc : c ∈ W₀ u w) : c ∈ T := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    have hwalk := (Finset.mem_filter.mp (show p ∈ v40Walks G u w from hp)).2
    exact Finset.mem_product.mpr ⟨v117_edge_color_mem E Cres HE S hS i j k hk _ _ hwalk.1,
      Finset.mem_product.mpr ⟨v117_edge_color_mem E Cres HE S hS i j k hk _ _ hwalk.2.1,
      Finset.mem_product.mpr ⟨v117_edge_color_mem E Cres HE S hS i j k hk _ _ hwalk.2.2.1,
      v117_edge_color_mem E Cres HE S hS i j k hk _ _ hwalk.2.2.2⟩⟩⟩
  have hcount : ∀ x ∈ v133Diff A, c0 ≤ ((W x).card:ℝ) := by
    intro x hx
    obtain ⟨u,hu,w,hw,he⟩ := hends x hx
    have hsub : W₀ u w ⊆ W x := by
      intro c hc
      apply Finset.mem_filter.mpr
      refine ⟨hword u w c hc,?_⟩
      have hwit := v118_actual_word_residual E Cres HE S hS i j k l hi hj hk hij hik hjk
        hli hlj hlk u w r hr hR c hc
      simpa [W,q,N,he,sub_neg_eq_add,E,v124Restrict] using hwit
    exact (hpaths u hu w hw).trans (by exact_mod_cast Finset.card_le_card hsub)
  have hz : (0:ℝ) ∈ N := by
    have hB := H.B_ge
    have hν := H.nu_ge
    refine ⟨fun _ => 0,?_,0,?_,?_⟩
    · intro a; simp; linarith
    · simp; positivity
    · simp [v116Shift]
  have hn : ∀ x ∈ N, -x ∈ N := by
    intro x hx
    obtain ⟨n,hn,u,hu,he⟩ := hx
    refine ⟨fun j => -n j,?_, -u,by simpa using hu,?_⟩
    · intro j; simpa using hn j
    · rw [he]
      simp [v116Shift,Finset.sum_neg_distrib] <;> ring
  obtain ⟨P,hPS,hp,hcover⟩ := v118_color_difference_cover (v133Diff A) T W q N hz hn
    (fun x _ => Finset.filter_subset _ _) c0 hc0 hcount
    (fun x _ c hc => (Finset.mem_filter.mp hc).2)
  have hT : (T.card:ℝ) ≤ D.M^4 := by
    have h := H.label_bound k hk
    have hpow := pow_le_pow_left₀ (show 0 ≤ ((D.labels k).card:ℝ) by positivity) h 4
    simpa [T,Finset.card_product,pow_succ, mul_assoc] using hpow
  refine ⟨A,P,hPS,hA,?_,?_,hcover⟩
  · rw [hAc]; exact hU
  · exact hp.trans (div_le_div_of_nonneg_right hT hc0.le)

end OpenAI086
