import OpenAI086.Section09_SparseCounting.ResidualData

/-! V125–V126: restricted pair budgets and consecutive mass ranges.
The range construction takes a descending list of distinct occupied scales.
It neither splits a scale nor assumes the existence of quartile cuts. -/
namespace OpenAI086

variable {gap : ℝ}

/-- A restricted pair of label sets bounds actual tuple occurrences,
including the multiplicity of a pair across different scales. -/
theorem v125_restricted_pair_mass {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) (A B : Finset ℝ) :
    (∑ s ∈ S, ((v124Restrict D (fun _ a => a i ∈ A ∧ a j ∈ B)).count s:ℝ)) ≤
      D.L*(A.card:ℝ)*(B.card:ℝ) := by
  classical
  let E := v124Restrict D (fun _ a => a i ∈ A ∧ a j ∈ B)
  have he : v117BlockPairs E S i j ⊆ A.product B := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    obtain ⟨s,hs,a,ha,h1,h2⟩ := hp'
    have h := ((v124_restrict_mem D _ s a).mp ha).2
    exact Finset.mem_product.mpr ⟨h1 ▸ h.1,h2 ▸ h.2⟩
  have hc := Finset.card_le_card he
  rw [Finset.card_product] at hc
  have hc' : ((v117BlockPairs E S i j).card:ℝ) ≤ (A.card:ℝ)*(B.card:ℝ) := by exact_mod_cast hc
  calc
    _ ≤ D.L*((v117BlockPairs E S i j).card:ℝ) :=
      v117_block_mass_le_edges E Cres (v124_restrict_hypotheses D Cres H _) S hS i j hi hj hij
    _ ≤ D.L*((A.card:ℝ)*(B.card:ℝ)) := mul_le_mul_of_nonneg_left hc' (by linarith [H.L_ge])
    _ = _ := by ring

/-- The exact nonfuture core/core estimate, with actual disjoint
nonfuture sets on each block. The block cap is an explicit premise. -/
theorem v125_nonfuture_core_pair {d J : ℕ} (D : V116ProgressionData d)
    (Cres α : ℝ) (H : V116SparseHypotheses D Cres gap) (hα : 0 ≤ α)
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (S : Fin J → Finset ℤ) (hS : ∀ b, S b ⊆ D.scales)
    (Ai Aj : Fin J → Finset ℝ)
    (hAi : ∀ b, Ai b ⊆ D.labels i) (hAj : ∀ b, Aj b ⊆ D.labels j)
    (hcap : ∀ b, (∑ s ∈ S b, (D.count s:ℝ)) ≤ α*D.M^2) :
    (∑ b : Fin J, ∑ s ∈ S b,
      ((v124Restrict D (fun _ a => a i ∈ v119Nonfuture J Ai b ∧
        a j ∈ v119Nonfuture J Aj b)).count s:ℝ)) ≤ Real.sqrt (D.L*α)*D.M^2 := by
  classical
  let x : Fin J → ℝ := fun b => (v119Nonfuture J Ai b).card
  let y : Fin J → ℝ := fun b => (v119Nonfuture J Aj b).card
  let m : Fin J → ℝ := fun b => ∑ s ∈ S b,
    ((v124Restrict D (fun _ a => a i ∈ v119Nonfuture J Ai b ∧
      a j ∈ v119Nonfuture J Aj b)).count s:ℝ)
  apply v52_nonfuture_pair_mass m x y α D.L D.M hα (by linarith [H.L_ge])
    (by linarith [H.M_ge]) (fun _ => by dsimp [x]; positivity)
    (fun _ => by dsimp [y]; positivity) (fun _ => by dsimp [m]; positivity)
  · exact (v119_nonfuture_budget J Ai (D.labels i) hAi).trans (H.label_bound i hi)
  · exact (v119_nonfuture_budget J Aj (D.labels j) hAj).trans (H.label_bound j hj)
  · intro b
    apply le_trans _ (hcap b)
    apply Finset.sum_le_sum
    intro s _
    dsimp [m,V116ProgressionData.count,v124Restrict]
    exact_mod_cast Finset.card_filter_le _ _
  · intro b
    exact v125_restricted_pair_mass D Cres H (S b) (hS b) i j hi hj hij _ _

/-- The number of future assignments: one current block, one excluded
role, and one block/subset pair for each of the three core roles. -/
theorem v125_combination_budget (J K : ℕ)
    (C : Finset (Fin J × Fin 4 × (Fin J × Fin K) × (Fin J × Fin K) × (Fin J × Fin K))) :
    C.card ≤ 4*J^4*K^3 := by
  classical
  have h := Finset.card_le_univ C
  simpa [Fintype.card_prod,pow_succ, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

noncomputable def v126Mass {A : Type*} (w : A → ℝ) (xs : List A) : ℝ := (xs.map w).sum

theorem v126_mass_append {A : Type*} (w : A → ℝ) (xs ys : List A) :
    v126Mass w (xs++ys) = v126Mass w xs+v126Mass w ys := by simp [v126Mass]

/-- Stop before the first bin which would exceed the requested mass.
The undershoot is at most one bin. No mass is thrown away. -/
theorem v126_prefix_cut {A : Type*} (w : A → ℝ) (xs : List A) (t δ : ℝ)
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hw : ∀ a ∈ xs, 0 ≤ w a ∧ w a ≤ δ)
    (hm : t ≤ v126Mass w xs) :
    ∃ P R : List A, xs = P++R ∧ t-δ ≤ v126Mass w P ∧ v126Mass w P ≤ t := by
  induction xs generalizing t with
  | nil =>
    have he : t = 0 := le_antisymm (by simpa [v126Mass] using hm) ht
    exact ⟨[],[],rfl,by simp [v126Mass,he,hδ],by simp [v126Mass,he]⟩
  | cons a xs ih =>
    have ha := hw a (by simp)
    by_cases h : w a ≤ t
    · have hm' : t-w a ≤ v126Mass w xs := by
        simp only [v126Mass,List.map_cons,List.sum_cons] at hm ⊢
        linarith
      obtain ⟨P,R,he,hlo,hhi⟩ := ih (t-w a) (sub_nonneg.mpr h)
        (fun b hb => hw b (by simp [hb])) hm'
      refine ⟨a::P,R,?_,?_,?_⟩
      · simp [he]
      · simp only [v126Mass,List.map_cons,List.sum_cons] at hlo ⊢
        linarith
      · simp only [v126Mass,List.map_cons,List.sum_cons] at hhi ⊢
        linarith
    · exact ⟨[],a::xs,rfl,by simp [v126Mass] <;> linarith [ha.2],by simpa [v126Mass] using ht⟩

/-- Four ordered ranges, using three prefix cuts. With δ ≤ total/8,
each of the four ranges carries at least one eighth of the total.
This alternative to discarding quartile-crossing bins retains all bins. -/
theorem v126_four_ranges {A : Type*} (w : A → ℝ) (xs : List A) (δ : ℝ)
    (hδ : 0 ≤ δ) (hw : ∀ a ∈ xs, 0 ≤ w a ∧ w a ≤ δ)
    (hm : 8*δ ≤ v126Mass w xs) :
    ∃ A B C F : List A, xs = A++B++C++F ∧
      v126Mass w xs/8 ≤ v126Mass w A ∧ v126Mass w xs/8 ≤ v126Mass w B ∧
      v126Mass w xs/8 ≤ v126Mass w C ∧ v126Mass w xs/8 ≤ v126Mass w F := by
  let T := v126Mass w xs
  have hT : 0 ≤ T := by dsimp [T]; linarith
  obtain ⟨A,R,hAR,hA,hA'⟩ := v126_prefix_cut w xs (T/4) δ (by positivity) hδ hw (by dsimp [T]; linarith)
  have hR : T = v126Mass w A+v126Mass w R := by dsimp [T]; rw [hAR,v126_mass_append]
  have hwR : ∀ a ∈ R, 0 ≤ w a ∧ w a ≤ δ := by
    intro a ha
    apply hw a
    rw [hAR]
    exact List.mem_append.mpr (Or.inr ha)
  obtain ⟨B,S,hBS,hB,hB'⟩ := v126_prefix_cut w R (T/4) δ (by positivity) hδ hwR (by linarith)
  have hS : v126Mass w R = v126Mass w B+v126Mass w S := by rw [hBS,v126_mass_append]
  have hwS : ∀ a ∈ S, 0 ≤ w a ∧ w a ≤ δ := by
    intro a ha
    apply hwR a
    rw [hBS]
    exact List.mem_append.mpr (Or.inr ha)
  obtain ⟨C,F,hCF,hC,hC'⟩ := v126_prefix_cut w S (T/4) δ (by positivity) hδ hwS (by linarith)
  have hF : v126Mass w S = v126Mass w C+v126Mass w F := by rw [hCF,v126_mass_append]
  change 8*δ ≤ T at hm
  refine ⟨A,B,C,F,?_,?_,?_,?_,?_⟩
  · rw [hAR,hBS,hCF]
    simp [List.append_assoc]
  · change T/8 ≤ _; linarith
  · change T/8 ≤ _; linarith
  · change T/8 ≤ _; linarith
  · change T/8 ≤ _; linarith

/-- Mass lower bounds imply occupied-bin counts at the actual cap. -/
theorem v126_occupied_count {A : Type*} (w : A → ℝ) (S : Finset A)
    (δ M ρ : ℝ) (hδ : 0 < δ) (hM : 0 < M)
    (hw : ∀ s ∈ S, w s ≤ δ*M^2) (hm : ρ*M^2/8 ≤ ∑ s ∈ S, w s) :
    ρ/(8*δ) ≤ (S.card:ℝ) := by
  have hc : (∑ s ∈ S, w s) ≤ (S.card:ℝ)*(δ*M^2) := by
    calc
      _ ≤ ∑ _s ∈ S, δ*M^2 := Finset.sum_le_sum hw
      _ = _ := by simp
  apply (div_le_iff₀ (show 0 < 8*δ by positivity)).mpr
  apply (mul_le_mul_right (show 0 < M^2 by positivity)).mp
  nlinarith only [hm,hc]

end OpenAI086
