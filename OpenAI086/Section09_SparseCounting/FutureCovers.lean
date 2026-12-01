import OpenAI086.Section09_SparseCounting.DifferencePacking
import OpenAI086.Versioned.PaperV52SparseNonfuture

/-! V119: finite residual-label iteration, and actual nonfuture sets.
The dense-cover oracle below is an explicit obligation on every residual
set, not an asserted result about the progression data. -/
namespace OpenAI086

/-- Iterate removal of large good pieces until the residual is small.
The cardinality budget holds for the actual removed labels. -/
theorem v119_iterative_removal {A : Type*} (S : Finset A) (small good : Finset A → Prop)
    (k : ℕ) (hk : 0 < k)
    (hstep : ∀ R ⊆ S, ¬ small R → ∃ B ⊆ R, k ≤ B.card ∧ good B) :
    ∃ (pieces : List (Finset A)) (R : Finset A), R ⊆ S ∧ small R ∧
      (∀ B ∈ pieces, B ⊆ S ∧ good B ∧ k ≤ B.card) ∧
      (∀ a ∈ S, a ∈ R ∨ ∃ B ∈ pieces, a ∈ B) ∧
      pieces.length*k + R.card ≤ S.card := by
  classical
  have aux : ∀ n : ℕ, ∀ T : Finset A, T ⊆ S → T.card = n →
    ∃ (pieces : List (Finset A)) (R : Finset A), R ⊆ T ∧ small R ∧
      (∀ B ∈ pieces, B ⊆ T ∧ good B ∧ k ≤ B.card) ∧
      (∀ a ∈ T, a ∈ R ∨ ∃ B ∈ pieces, a ∈ B) ∧
      pieces.length*k + R.card ≤ T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTS hn
      by_cases ht : small T
      · exact ⟨[],T,fun _ h => h,ht,by simp,fun a ha => Or.inl ha,by simp⟩
      · obtain ⟨B,hBT,hB,hgood⟩ := hstep T hTS ht
        let U := T \ B
        have hUT : U ⊆ T := by
          intro a ha
          exact (Finset.mem_sdiff.mp ha).1
        have hc : U.card + B.card = T.card := by
          have hu : U ∪ B = T := by
            ext a
            simp only [Finset.mem_union, U, Finset.mem_sdiff]
            constructor
            · rintro (h | h)
              · exact h.1
              · exact hBT h
            · intro ha
              by_cases hb : a ∈ B
              · exact Or.inr hb
              · exact Or.inl ⟨ha,hb⟩
          have hi : U ∩ B = ∅ := by
            ext a
            simp [U]
          have hh := Finset.card_union_add_card_inter U B
          rw [hu,hi,Finset.card_empty,add_zero] at hh
          omega
        have hlt : U.card < n := by omega
        obtain ⟨ps,R,hRU,hs,hps,hcov,hbudget⟩ := ih U.card hlt U (hUT.trans hTS) rfl
        refine ⟨B::ps,R,hRU.trans hUT,hs,?_,?_,?_⟩
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hC
          · exact ⟨hBT,hgood,hB⟩
          · obtain ⟨h1,h2,h3⟩ := hps C hC
            exact ⟨h1.trans hUT,h2,h3⟩
        · intro a ha
          by_cases hab : a ∈ B
          · exact Or.inr ⟨B,by simp,hab⟩
          · have hau : a ∈ U := Finset.mem_sdiff.mpr ⟨ha,hab⟩
            rcases hcov a hau with hr | ⟨C,hC,hac⟩
            · exact Or.inl hr
            · exact Or.inr ⟨C,by simp [hC],hac⟩
        · simp only [List.length_cons, Nat.add_mul, one_mul]
          omega
  exact aux S.card S (fun _ h => h) rfl

/-- Labels with an own-block cover and no strictly later cover. -/
noncomputable def v119Nonfuture {A : Type*} (J : ℕ) (cover : Fin J → Finset A)
    (b : Fin J) : Finset A := by
  classical
  exact (cover b).filter (fun a => ¬ ∃ c : Fin J, b < c ∧ a ∈ cover c)

/-- The sets used in the nonfuture-pair budget are genuinely disjoint. -/
theorem v119_nonfuture_disjoint {A : Type*} (J : ℕ) (cover : Fin J → Finset A)
    (b c : Fin J) (hbc : b ≠ c) :
    Disjoint (v119Nonfuture J cover b) (v119Nonfuture J cover c) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a hb hc
  have hb' := Finset.mem_filter.mp hb
  have hc' := Finset.mem_filter.mp hc
  rcases lt_or_gt_of_ne hbc with h | h
  · exact hb'.2 ⟨c,h,hc'.1⟩
  · exact hc'.2 ⟨b,h,hb'.1⟩

/-- Sum of actual nonfuture-label cardinalities is bounded by the
ambient role-label cardinality. -/
theorem v119_nonfuture_budget {A : Type*} (J : ℕ) (cover : Fin J → Finset A)
    (all : Finset A) (hcover : ∀ b, cover b ⊆ all) :
    (∑ b : Fin J, ((v119Nonfuture J cover b).card:ℝ)) ≤ all.card := by
  classical
  apply v118_disjoint_witness_budget Finset.univ all (v119Nonfuture J cover)
  · intro b _ a ha
    exact hcover b (Finset.mem_filter.mp ha).1
  · intro b _ c _ hbc
    exact v119_nonfuture_disjoint J cover b c hbc

/-- A future choice is genuinely in a later cover; use choice only for
this finite selection, not as a mathematical existence assumption. -/
noncomputable def v119FutureChoice {A : Type*} {J : ℕ} (cover : Fin J → Finset A)
    (b : Fin J) (a : A) (h : a ∈ cover b) (hf : a ∉ v119Nonfuture J cover b) : Fin J := by
  classical
  apply Classical.choose (show ∃ c : Fin J, b < c ∧ a ∈ cover c from ?_)
  by_contra hn
  exact hf (Finset.mem_filter.mpr ⟨h,hn⟩)

theorem v119_future_choice_spec {A : Type*} {J : ℕ} (cover : Fin J → Finset A)
    (b : Fin J) (a : A) (h : a ∈ cover b) (hf : a ∉ v119Nonfuture J cover b) :
    b < v119FutureChoice cover b a h hf ∧ a ∈ cover (v119FutureChoice cover b a h hf) := by
  classical
  unfold v119FutureChoice
  exact Classical.choose_spec _

/-- Actual sparse scales below the cap cannot carry positive mass when
the number of labels is zero. The generic iteration above also handles
an empty residual without any nonempty-set convention. -/
theorem v119_empty_tuple_mass {d : ℕ} (D : V116ProgressionData d) (S : Finset ℤ)
    (h : ∀ s ∈ S, D.tuples s = ∅) : (∑ s ∈ S, (D.count s:ℝ)) = 0 := by
  apply Finset.sum_eq_zero
  intro s hs
  simp [V116ProgressionData.count,h s hs]

end OpenAI086
