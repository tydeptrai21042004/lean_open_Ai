import OpenAI086.Section09_SparseCounting.SlabLocalization

/-! Actual occurrence accounting, p.84. The geometric bound on each future
combination is still an explicit premise of the final assembly. -/
namespace OpenAI086

noncomputable def v200Covered {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (s : ℤ) : Finset V116Tuple := by
  classical
  exact (D.tuples s).filter (fun a => ∀ i ∈ D.core, a i ∈ v150Own C b i)

noncomputable def v200PairMass {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (i j : Fin 4) : ℝ := by
  classical
  exact ∑ b : Fin J, ∑ s ∈ S b,
    (((v200Covered D C b s).filter (fun a => ¬ v150Future D C b a i ∧
      ¬ v150Future D C b a j)).card : ℝ)

noncomputable def v200KeyMass {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : V150Key J K) : ℝ := by
  classical
  exact ∑ s ∈ S key.1,
    (((v200Covered D C key.1 s).filter (fun a => v150Fits D C key.1 a key)).card : ℝ)

/-- The actual covered occurrence is in both nonfuture label sets. -/
theorem v200_core_pair_subset {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (s : ℤ)
    (i j : Fin 4) (hi : i ∈ D.core) (hj : j ∈ D.core) :
    (v200Covered D C b s).filter (fun a => ¬ v150Future D C b a i ∧ ¬ v150Future D C b a j) ⊆
      (v124Restrict D (fun _ a => a i ∈ v119Nonfuture J (fun e => v150Own C e i) b ∧
        a j ∈ v119Nonfuture J (fun e => v150Own C e j) b)).tuples s := by
  classical
  intro a ha
  obtain ⟨ha,hni,hnj⟩ := Finset.mem_filter.mp ha
  obtain ⟨ht,hc⟩ := Finset.mem_filter.mp ha
  exact (v124_restrict_mem D _ s a).mpr ⟨ht,
    (v150_nonfuture_core D C b a i hi (hc i hi)).mp hni,
    (v150_nonfuture_core D C b a j hj (hc j hj)).mp hnj⟩

/-- For a core/side pair only the core nonfuture restriction is needed. -/
theorem v200_core_side_subset {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (s : ℤ)
    (i j : Fin 4) (hi : i ∈ D.core) :
    (v200Covered D C b s).filter (fun a => ¬ v150Future D C b a i ∧ ¬ v150Future D C b a j) ⊆
      (v124Restrict D (fun _ a => a i ∈ v119Nonfuture J (fun e => v150Own C e i) b)).tuples s := by
  classical
  intro a ha
  obtain ⟨ha,hni,_⟩ := Finset.mem_filter.mp ha
  obtain ⟨ht,hc⟩ := Finset.mem_filter.mp ha
  exact (v124_restrict_mem D _ s a).mpr ⟨ht,
    (v150_nonfuture_core D C b a i hi (hc i hi)).mp hni⟩

theorem v200_pair_mass_symm {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (i j : Fin 4) :
    v200PairMass D C S i j = v200PairMass D C S j i := by
  classical
  unfold v200PairMass
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  ext a
  simp only [Finset.mem_filter]
  tauto

/-- No pair of distinct roles can both be sides. -/
theorem v200_some_core (core : Finset (Fin 4)) (hc : 3 ≤ core.card)
    (i j : Fin 4) (hij : i ≠ j) : i ∈ core ∨ j ∈ core := by
  classical
  by_contra! h
  have hs : core ⊆ (Finset.univ : Finset (Fin 4)) \ {i,j} := by
    intro x hx
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact h.1 hx
    · exact h.2 hx
  have hcard := Finset.card_le_card hs
  rw [Finset.card_sdiff (Finset.subset_univ _)] at hcard
  simp [hij] at hcard
  omega

/-- Integrate the two actual nonfuture estimates for an arbitrary role pair. -/
theorem v200_nonfuture_pair {d J K : ℕ} (D : V116ProgressionData d)
    (Cres gap α : ℝ) (H : V116SparseHypotheses D Cres gap) (hα : 0 ≤ α)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (hS : ∀ b, S b ⊆ D.scales) (hdis : ∀ b c, b ≠ c → Disjoint (S b) (S c))
    (hC : ∀ b i, i ∈ D.core → v150Own C b i ⊆ D.labels i)
    (hcap : ∀ b, (∑ s ∈ S b, (D.count s:ℝ)) ≤ α*D.M^2)
    (i j : Fin 4) (hij : i ≠ j) :
    v200PairMass D C S i j ≤ Real.sqrt (D.L*α)*D.M^2 := by
  classical
  have hsize : 3 ≤ D.core.card := by rcases H.core_card with h | h <;> omega
  have hside (k : Fin 4) (hk : k ∉ D.core) : D.core.card=3 := by
    rcases H.core_card with h | h
    · exact h
    · have hs : D.core ⊆ (Finset.univ : Finset (Fin 4)).erase k := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => hk (e ▸ hx),Finset.mem_univ _⟩
      have hc := Finset.card_le_card hs
      simp at hc
      omega
  have hcs (i j : Fin 4) (hi : i ∈ D.core) (hj : j ∉ D.core) :
      v200PairMass D C S i j ≤ Real.sqrt (D.L*α)*D.M^2 := by
    apply le_trans _ (v135_nonfuture_core_side D Cres α H (hside j hj) hα i hi S hS hdis
      (fun b => v150Own C b i) (fun b => hC b i hi) hcap)
    unfold v200PairMass
    apply Finset.sum_le_sum
    intro b _
    apply Finset.sum_le_sum
    intro s _
    exact_mod_cast Finset.card_le_card (v200_core_side_subset D C b s i j hi)
  by_cases hi : i ∈ D.core
  · by_cases hj : j ∈ D.core
    · apply le_trans _ (v125_nonfuture_core_pair D Cres α H hα i j hi hj hij S hS
        (fun b => v150Own C b i) (fun b => v150Own C b j)
        (fun b => hC b i hi) (fun b => hC b j hj) hcap)
      unfold v200PairMass
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro s _
      exact_mod_cast Finset.card_le_card (v200_core_pair_subset D C b s i j hi hj)
    · exact hcs i j hi hj
  · have hj := (v200_some_core D.core hsize i j hij).resolve_left hi
    rw [v200_pair_mass_symm]
    exact hcs j i hj hi

/-- A future key is charged only in its own current block. -/
theorem v200_wrong_block_empty {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (s : ℤ)
    (key : V150Key J K) (hb : key.1 ≠ b) :
    (v200Covered D C b s).filter (fun a => v150Fits D C b a key) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact hb (Finset.mem_filter.mp ha).2.1

/-- All pair and future costs account for the retained occurrences. This
is an actual finite sum, not an assumed assignment of abstract masses. -/
theorem v200_covered_mass {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) :
    (∑ b : Fin J, ∑ s ∈ S b, ((v200Covered D C b s).card:ℝ)) ≤
      (∑ ij ∈ ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)),
        v200PairMass D C S ij.1 ij.2) + ∑ key : V150Key J K, v200KeyMass D C S key := by
  classical
  let P := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)
  let A := fun b s (ij : Fin 4 × Fin 4) =>
    (((v200Covered D C b s).filter (fun a => ¬ v150Future D C b a ij.1 ∧ ¬ v150Future D C b a ij.2)).card:ℝ)
  let B := fun b s (key : V150Key J K) =>
    (((v200Covered D C b s).filter (fun a => v150Fits D C b a key)).card:ℝ)
  have hB (key : V150Key J K) : (∑ b : Fin J, ∑ s ∈ S b, B b s key) = v200KeyMass D C S key := by
    rw [Finset.sum_eq_single key.1]
    · rfl
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro s _
      simp [B,v200_wrong_block_empty D C b s key (Ne.symm hb)]
    · simp
  calc
    _ ≤ ∑ b : Fin J, ∑ s ∈ S b, ((∑ ij ∈ P, A b s ij) + ∑ key : V150Key J K, B b s key) := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro s _
      exact_mod_cast v150_block_classification_count D C b (v200Covered D C b s)
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · have hinner (b : Fin J) : (∑ s ∈ S b, ∑ ij ∈ P, A b s ij) =
            ∑ ij ∈ P, ∑ s ∈ S b, A b s ij := Finset.sum_comm
        simp only [hinner]
        rw [Finset.sum_comm]
        <;> rfl
      · have hinner (b : Fin J) : (∑ s ∈ S b, ∑ key : V150Key J K, B b s key) =
            ∑ key : V150Key J K, ∑ s ∈ S b, B b s key := Finset.sum_comm
        simp only [hinner]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun key _ => hB key)

/-- Account for every occurrence, including those discarded before the
nonfuture/future dichotomy. Overlap of key classes is harmless. -/
theorem v200_total_mass {d J K : ℕ} (D : V116ProgressionData d)
    (Cres gap α κ : ℝ) (H : V116SparseHypotheses D Cres gap)
    (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (hS : ∀ b, S b ⊆ D.scales) (hdis : ∀ b c, b ≠ c → Disjoint (S b) (S c))
    (hC : ∀ b i, i ∈ D.core → v150Own C b i ⊆ D.labels i)
    (hcap : ∀ b, (∑ s ∈ S b, (D.count s:ℝ)) ≤ α*D.M^2)
    (hrole : ∀ b, ∀ i ∈ D.core,
      (∑ s ∈ S b, (((D.tuples s).filter (fun a => a i ∉ v150Own C b i)).card:ℝ)) ≤ κ*D.M^2) :
    (∑ b : Fin J, ∑ s ∈ S b, (D.count s:ℝ)) ≤
      4*(J:ℝ)*κ*D.M^2 + 6*Real.sqrt (D.L*α)*D.M^2 +
        ∑ key : V150Key J K, v200KeyMass D C S key := by
  classical
  let P := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)
  have hP : P.card = 6 := by
    have h : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)).card = 6 := by decide
    exact h
  let U := fun (b : Fin J) (s : ℤ) =>
    (((D.tuples s).filter (fun a => ∃ i ∈ D.core, a i ∉ v150Own C b i)).card:ℝ)
  have hsplit (b : Fin J) (s : ℤ) : (D.count s:ℝ) = U b s + ((v200Covered D C b s).card:ℝ) := by
    have he : (D.tuples s).filter (fun a => ∃ i ∈ D.core, a i ∉ v150Own C b i) =
        (D.tuples s).filter (fun a => ¬ ∀ i ∈ D.core, a i ∈ v150Own C b i) := by
      ext a
      simp only [Finset.mem_filter]
      push_neg <;> rfl
    let F := (D.tuples s).filter (fun a => ∀ i ∈ D.core, a i ∈ v150Own C b i)
    let G := (D.tuples s).filter (fun a => ¬ ∀ i ∈ D.core, a i ∈ v150Own C b i)
    have hdis : Disjoint G F := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have huf : G ∪ F = D.tuples s := by
      ext a
      simp only [G,F,Finset.mem_union,Finset.mem_filter]
      tauto
    have hcard := Finset.card_union_of_disjoint hdis
    rw [huf] at hcard
    dsimp [U,v200Covered,V116ProgressionData.count]
    rw [he]
    exact_mod_cast hcard
  have hpair : (∑ ij ∈ P, v200PairMass D C S ij.1 ij.2) ≤ 6*Real.sqrt (D.L*α)*D.M^2 := by
    calc
      _ ≤ ∑ _ij ∈ P, Real.sqrt (D.L*α)*D.M^2 := by
        apply Finset.sum_le_sum
        intro ij hij
        exact v200_nonfuture_pair D Cres gap α H hα C S hS hdis hC hcap ij.1 ij.2
          (ne_of_lt (Finset.mem_filter.mp hij).2)
      _ = _ := by simp [hP,mul_assoc]
  have hu := v150_global_uncovered D C S κ hκ hrole
  have ht := v200_covered_mass D C S
  calc
    _ = (∑ b : Fin J, ∑ s ∈ S b, U b s) + (∑ b : Fin J, ∑ s ∈ S b, ((v200Covered D C b s).card:ℝ)) := by
      simp only [hsplit,Finset.sum_add_distrib]
    _ ≤ _ := by
      have hU : (∑ b : Fin J, ∑ s ∈ S b, U b s) ≤ 4*(J:ℝ)*κ*D.M^2 := hu
      change (∑ b : Fin J, ∑ s ∈ S b, ((v200Covered D C b s).card:ℝ)) ≤
        (∑ ij ∈ P, v200PairMass D C S ij.1 ij.2) + ∑ key : V150Key J K, v200KeyMass D C S key at ht
      linarith only [hU,ht,hpair]

end OpenAI086
