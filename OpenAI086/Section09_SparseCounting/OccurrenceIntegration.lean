import OpenAI086.Section09_SparseCounting.DenseCoverIntegration

/-! V134–V136: real-valued iteration budgets, side incidence, and actual
anchor extraction. All statements concern finite sets of paper tuples. -/
namespace OpenAI086

variable {gap : ℝ}

/-- Iterate the integrated residual-cover theorem with a real threshold,
without imposing an artificial integer lower bound on the input mass. -/
theorem v134_real_removal {A : Type*} (S : Finset A) (small good : Finset A → Prop)
    (k : ℝ) (hk : 0 < k)
    (hstep : ∀ R ⊆ S, ¬ small R → ∃ B ⊆ R, k ≤ (B.card:ℝ) ∧ good B) :
    ∃ (pieces : List (Finset A)) (R : Finset A), R ⊆ S ∧ small R ∧
      (∀ B ∈ pieces, B ⊆ S ∧ good B ∧ k ≤ (B.card:ℝ)) ∧
      (∀ a ∈ S, a ∈ R ∨ ∃ B ∈ pieces, a ∈ B) ∧
      (pieces.length:ℝ)*k + (R.card:ℝ) ≤ S.card := by
  classical
  have aux : ∀ n : ℕ, ∀ T : Finset A, T ⊆ S → T.card = n →
    ∃ (pieces : List (Finset A)) (R : Finset A), R ⊆ T ∧ small R ∧
      (∀ B ∈ pieces, B ⊆ T ∧ good B ∧ k ≤ (B.card:ℝ)) ∧
      (∀ a ∈ T, a ∈ R ∨ ∃ B ∈ pieces, a ∈ B) ∧
      (pieces.length:ℝ)*k+(R.card:ℝ) ≤ T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTS ht
      by_cases hs : small T
      · exact ⟨[],T,fun _ h => h,hs,by simp,fun a ha => Or.inl ha,by simp⟩
      · obtain ⟨B,hBT,hB,hgood⟩ := hstep T hTS hs
        let U := T \ B
        have hUT : U ⊆ T := fun _ h => (Finset.mem_sdiff.mp h).1
        have hc : U.card+B.card=T.card := by
          have hu : U ∪ B=T := by
            ext a
            simp only [U,Finset.mem_union,Finset.mem_sdiff]
            constructor
            · rintro (h | h)
              · exact h.1
              · exact hBT h
            · intro ha
              by_cases hb : a ∈ B
              · exact Or.inr hb
              · exact Or.inl ⟨ha,hb⟩
          have hd : U ∩ B=∅ := by ext a; simp [U]
          have h := Finset.card_union_add_card_inter U B
          rw [hu,hd,Finset.card_empty,add_zero] at h
          omega
        have hBp : 0 < B.card := by
          have hpos : 0 < (B.card:ℝ) := hk.trans_le hB
          exact_mod_cast hpos
        have hlt : U.card < n := by omega
        obtain ⟨ps,R,hRU,hsmall,hps,hcov,hbudget⟩ := ih U.card hlt U (hUT.trans hTS) rfl
        refine ⟨B::ps,R,hRU.trans hUT,hsmall,?_,?_,?_⟩
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hC
          · exact ⟨hBT,hgood,hB⟩
          · obtain ⟨h1,h2,h3⟩ := hps C hC
            exact ⟨h1.trans hUT,h2,h3⟩
        · intro a ha
          by_cases hab : a ∈ B
          · exact Or.inr ⟨B,by simp,hab⟩
          · rcases hcov a (Finset.mem_sdiff.mpr ⟨ha,hab⟩) with hr | ⟨C,hC,hac⟩
            · exact Or.inl hr
            · exact Or.inr ⟨C,by simp [hC],hac⟩
        · have hc' : (U.card:ℝ)+(B.card:ℝ)=T.card := by exact_mod_cast hc
          simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
          linarith
  exact aux S.card S (fun _ h => h) rfl

/-- The actual per-role/block iteration. The uncovered occurrence mass
is small and every piece has a difference cover obtained from V133. -/
theorem v134_block_covers {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i j k l : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (κ r : ℝ) (hκ : 0 < κ) (hr : 0 ≤ r) (hR : ∀ s ∈ S, D.radius s ≤ r) :
    ∃ (pieces : List (Finset ℝ)) (R : Finset ℝ), R ⊆ D.labels i ∧
      (∑ s ∈ S, ((v124Restrict D (fun _ a => a i ∈ R)).count s:ℝ)) ≤ κ*D.M^2 ∧
      (∀ A ∈ pieces, A ⊆ D.labels i ∧ ∃ P : Finset ℝ, P ⊆ v133Diff A ∧
        (P.card:ℝ) ≤ D.M^4/((κ/D.L)^5*D.M^3/(8*1600^2)) ∧
        (∀ x ∈ v133Diff A, ∃ y ∈ P, ∃ u ∈ v118Neighborhood D.zeta (24*D.B) (4*D.ν*r),
          ∃ v ∈ v118Neighborhood D.zeta (24*D.B) (4*D.ν*r), x-y=u-v)) ∧
      (∀ a ∈ D.labels i, a ∈ R ∨ ∃ A ∈ pieces, a ∈ A) ∧
      (pieces.length:ℝ)*((κ/D.L)*D.M/5) ≤ D.M := by
  classical
  let small := fun R : Finset ℝ =>
    (∑ s ∈ S, ((v124Restrict D (fun _ a => a i ∈ R)).count s:ℝ)) ≤ κ*D.M^2
  let good := fun A : Finset ℝ => ∃ P : Finset ℝ, P ⊆ v133Diff A ∧
    (P.card:ℝ) ≤ D.M^4/((κ/D.L)^5*D.M^3/(8*1600^2)) ∧
    (∀ x ∈ v133Diff A, ∃ y ∈ P, ∃ u ∈ v118Neighborhood D.zeta (24*D.B) (4*D.ν*r),
      ∃ v ∈ v118Neighborhood D.zeta (24*D.B) (4*D.ν*r), x-y=u-v)
  have hpos : 0 < (κ/D.L)*D.M/5 := by
    have hL := H.L_ge; have hM := H.M_ge; positivity
  obtain ⟨ps,R,hsub,hsmall,hps,hcov,hbudget⟩ := v134_real_removal (D.labels i) small good _ hpos (by
    intro T hT hns
    have hm : κ*D.M^2 ≤ ∑ s ∈ S, ((v124Restrict D (fun _ a => a i ∈ T)).count s:ℝ) :=
      le_of_lt (lt_of_not_ge hns)
    obtain ⟨A,P,hPS,hA,hAc,hPc,hcover⟩ := v133_residual_cover D Cres H S hS i j k l
      hi hj hk hij hik hjk hli hlj hlk T κ r hκ hr hR hm
    exact ⟨A,hA,hAc,P,hPS,hPc,hcover⟩)
  refine ⟨ps,R,hsub,hsmall,fun A ha => ⟨(hps A ha).1,(hps A ha).2.1⟩,hcov,?_⟩
  have hRc : 0 ≤ (R.card:ℝ) := by positivity
  linarith [H.label_bound i hi]

/-- Partition the restricted tuple count into the incidence of its
labels. No pair multiplicity is needed for this identity. -/
theorem v135_incidence_partition {d : ℕ} (D : V116ProgressionData d)
    (i : V116Role) (A : Finset ℝ) (s : ℤ) :
    ((v124Restrict D (fun _ a => a i ∈ A)).count s:ℝ) =
      ∑ x ∈ A, (v116LabelIncidence D i x s:ℝ) := by
  classical
  calc
    _ = ∑ a ∈ D.tuples s, if a i ∈ A then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp [V116ProgressionData.count,v124Restrict]
    _ = ∑ a ∈ D.tuples s, ∑ x ∈ A, if a i=x then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      simp [eq_comm]
    _ = ∑ x ∈ A, ∑ a ∈ D.tuples s, if a i=x then (1:ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp [v116LabelIncidence]

/-- Core/side occurrence mass follows from the actual side-incidence
hypothesis. This supplies the second pair type on p.84. -/
theorem v135_core_side_mass {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (hc : D.core.card=3)
    (i : V116Role) (hi : i ∈ D.core) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (A : Finset ℝ) (hA : A ⊆ D.labels i) :
    (∑ s ∈ S, ((v124Restrict D (fun _ a => a i ∈ A)).count s:ℝ)) ≤
      (A.card:ℝ)*(∑ s ∈ S, D.sideBudget s) := by
  classical
  calc
    _ = ∑ s ∈ S, ∑ x ∈ A, (v116LabelIncidence D i x s:ℝ) :=
      Finset.sum_congr rfl (fun s _ => v135_incidence_partition D i A s)
    _ ≤ ∑ s ∈ S, ∑ _x ∈ A, D.sideBudget s := by
      apply Finset.sum_le_sum
      intro s hs
      exact Finset.sum_le_sum (fun x hx => H.side_incidence hc s (hS hs) i hi x (hA hx))
    _ = _ := by
      rw [Finset.mul_sum]
      simp

/-- Actual first-range anchors: use the labels occurring at some scale
in the range, rather than assuming an anchor set with the desired size. -/
noncomputable def v136Anchors {d : ℕ} (D : V116ProgressionData d) (S : Finset ℤ)
    (i : V116Role) : Finset ℝ := by
  classical
  exact (S.biUnion D.tuples).image (fun a => a i)

theorem v136_anchor_mem {d : ℕ} (D : V116ProgressionData d) (S : Finset ℤ)
    (i : V116Role) (x : ℝ) : x ∈ v136Anchors D S i ↔
      ∃ s ∈ S, ∃ a ∈ D.tuples s, a i=x := by
  classical
  simp only [v136Anchors,Finset.mem_image,Finset.mem_biUnion]
  constructor
  · rintro ⟨a,⟨s,hs,ha⟩,he⟩; exact ⟨s,hs,a,ha,he⟩
  · rintro ⟨s,hs,a,ha,he⟩; exact ⟨a,⟨s,hs,ha⟩,he⟩

theorem v136_anchor_count {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (i j : V116Role) (hi : i ∈ D.core)
    (hj : j ∈ D.core) (hij : i ≠ j) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (ρ : ℝ) (hm : ρ*D.M^2/8 ≤ ∑ s ∈ S, (D.count s:ℝ)) :
    ρ*D.M/(8*D.L) ≤ ((v136Anchors D S i).card:ℝ) := by
  classical
  let A := v136Anchors D S i
  let E := v124Restrict D (fun _ a => a i ∈ A ∧ a j ∈ D.labels j)
  have he : ∀ s ∈ S, E.tuples s = D.tuples s := by
    intro s hs
    ext a
    rw [v124_restrict_mem]
    exact ⟨And.left,fun ha => ⟨ha,(v136_anchor_mem D S i (a i)).mpr ⟨s,hs,a,ha,rfl⟩,
      (H.tuple_labels s (hS hs) a ha).1 j hj⟩⟩
  have hmass := v125_restricted_pair_mass D Cres H S hS i j hi hj hij A (D.labels j)
  change (∑ s ∈ S, (E.count s:ℝ)) ≤ _ at hmass
  have hs : (∑ s ∈ S, (E.count s:ℝ)) = ∑ s ∈ S, (D.count s:ℝ) := by
    apply Finset.sum_congr rfl
    intro s hs
    simp [V116ProgressionData.count,he s hs]
  rw [hs] at hmass
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one H.L_ge
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one H.M_ge
  have hbound := hm.trans (hmass.trans (mul_le_mul_of_nonneg_left (H.label_bound j hj) (by positivity)))
  apply (div_le_iff₀ (show 0 < 8*D.L by positivity)).mpr
  apply (mul_le_mul_right hM).mp
  nlinarith only [hbound]

end OpenAI086
