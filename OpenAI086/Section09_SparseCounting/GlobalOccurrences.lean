import OpenAI086.Section09_SparseCounting.TranslatorSelection
import OpenAI086.Section09_SparseCounting.RangeIntegration

/-! Global occurrence classification for Lemma 9.1, p.84.
The finite keys record the current block, the excluded role, and three
actual future block/subset choices. No geometric bound is assumed here. -/
namespace OpenAI086

abbrev V150Key (J K : ℕ) :=
  Fin J × Fin 4 × (Fin J × Fin K) × (Fin J × Fin K) × (Fin J × Fin K)

/-- The three roles other than the excluded role, in increasing order. -/
def v150Roles (l : Fin 4) : Fin 3 → Fin 4 := l.succAbove

theorem v150_roles_ne (l : Fin 4) (r : Fin 3) : v150Roles l r ≠ l := by
  fin_cases l <;> fin_cases r <;> decide

theorem v150_roles_injective (l : Fin 4) : Function.Injective (v150Roles l) := by
  have h : ∀ l : Fin 4, ∀ i j : Fin 3, v150Roles l i = v150Roles l j → i = j := by decide
  exact h l

/-- Four roles either supply two distinct failures or all three roles
other than some excluded role succeed. This is pure finite logic. -/
theorem v150_role_dichotomy (F : Fin 4 → Prop) :
    (∃ i j : Fin 4, i < j ∧ ¬ F i ∧ ¬ F j) ∨
      (∃ l : Fin 4, F (v150Roles l 0) ∧ F (v150Roles l 1) ∧ F (v150Roles l 2)) := by
  classical
  by_cases h0 : F 0 <;> by_cases h1 : F 1 <;> by_cases h2 : F 2 <;> by_cases h3 : F 3 <;>
    first
    | exact Or.inl ⟨0,1,by decide,h0,h1⟩
    | exact Or.inl ⟨0,2,by decide,h0,h2⟩
    | exact Or.inl ⟨0,3,by decide,h0,h3⟩
    | exact Or.inl ⟨1,2,by decide,h1,h2⟩
    | exact Or.inl ⟨1,3,by decide,h1,h3⟩
    | exact Or.inl ⟨2,3,by decide,h2,h3⟩
    | exact Or.inr ⟨0,by exact h1,by exact h2,by exact h3⟩
    | exact Or.inr ⟨1,by exact h0,by exact h2,by exact h3⟩
    | exact Or.inr ⟨2,by exact h0,by exact h1,by exact h3⟩
    | exact Or.inr ⟨3,by exact h0,by exact h1,by exact h2⟩

noncomputable def v150Own {J K : ℕ} (C : Fin J → Fin 4 → Fin K → Finset ℝ)
    (b : Fin J) (i : Fin 4) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion (C b i)

theorem v150_own_mem {J K : ℕ} (C : Fin J → Fin 4 → Fin K → Finset ℝ)
    (b : Fin J) (i : Fin 4) (a : ℝ) : a ∈ v150Own C b i ↔ ∃ k, a ∈ C b i k := by
  classical
  simp [v150Own]

/-- Future is an actual later cover membership, and a side is never future. -/
def v150Future {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (a : V116Tuple) (i : Fin 4) : Prop :=
  i ∈ D.core ∧ ∃ c : Fin J, b < c ∧ ∃ k : Fin K, a i ∈ C c i k

/-- Exact predicate for a future combination. -/
def v150Fits {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (a : V116Tuple)
    (key : V150Key J K) : Prop :=
  key.1 = b ∧
  let l := key.2.1
  let p := key.2.2.1
  let q := key.2.2.2.1
  let r := key.2.2.2.2
  (v150Roles l 0 ∈ D.core ∧ b < p.1 ∧ a (v150Roles l 0) ∈ C p.1 (v150Roles l 0) p.2) ∧
  (v150Roles l 1 ∈ D.core ∧ b < q.1 ∧ a (v150Roles l 1) ∈ C q.1 (v150Roles l 1) q.2) ∧
  (v150Roles l 2 ∈ D.core ∧ b < r.1 ∧ a (v150Roles l 2) ∈ C r.1 (v150Roles l 2) r.2)

/-- Every retained tuple either has a nonfuture pair or has a genuine
future combination with actual labels and strictly later block indices. -/
theorem v150_classify {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (a : V116Tuple) :
    (∃ i j : Fin 4, i < j ∧ ¬ v150Future D C b a i ∧ ¬ v150Future D C b a j) ∨
      ∃ key : V150Key J K, v150Fits D C b a key := by
  rcases v150_role_dichotomy (v150Future D C b a) with h | ⟨l,h0,h1,h2⟩
  · exact Or.inl h
  · obtain ⟨hi,c,hc,k,hk⟩ := h0
    obtain ⟨hj,e,he,m,hm⟩ := h1
    obtain ⟨ht,f,hf,n,hn⟩ := h2
    exact Or.inr ⟨(b,l,(c,k),(e,m),(f,n)),rfl,⟨hi,hc,hk⟩,⟨hj,he,hm⟩,⟨ht,hf,hn⟩⟩

/-- For an own-block covered core label, failure of future membership
is exactly the nonfuture set used in the earlier square-root budget. -/
theorem v150_nonfuture_core {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (a : V116Tuple) (i : Fin 4)
    (hi : i ∈ D.core) (hc : a i ∈ v150Own C b i) :
    ¬ v150Future D C b a i ↔ a i ∈ v119Nonfuture J (fun e => v150Own C e i) b := by
  classical
  simp only [v119Nonfuture,Finset.mem_filter]
  constructor
  · intro h
    refine ⟨hc,?_⟩
    rintro ⟨e,he,hm⟩
    obtain ⟨k,hk⟩ := (v150_own_mem C e i (a i)).mp hm
    exact h ⟨hi,e,he,k,hk⟩
  · rintro ⟨_,h⟩ ⟨_,e,he,k,hk⟩
    exact h ⟨e,he,(v150_own_mem C e i (a i)).mpr ⟨k,hk⟩⟩

/-- A finite union bound for actual occurrence sets. It is useful
both for missing-own-cover losses and for sums over combination keys. -/
theorem v150_cover_card {A I : Type*} (S : Finset A) (Iset : Finset I)
    (pieces : I → Finset A) (h : ∀ x ∈ S, ∃ i ∈ Iset, x ∈ pieces i) :
    S.card ≤ ∑ i ∈ Iset, (pieces i).card := by
  classical
  calc
    S.card ≤ (Iset.biUnion pieces).card := Finset.card_le_card (by
      intro x hx
      exact Finset.mem_biUnion.mpr (h x hx))
    _ ≤ _ := Finset.card_biUnion_le

/-- The global counting argument does not require a disjoint choice of
future keys: a cover by all admissible keys gives the same upper bound.
The pair family is indexed by the six ordered-increasing pairs. -/
theorem v150_block_classification_count {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (E : Finset V116Tuple) :
    E.card ≤
      (∑ ij ∈ ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2)),
        (E.filter (fun a => ¬ v150Future D C b a ij.1 ∧ ¬ v150Future D C b a ij.2)).card) +
      ∑ key : V150Key J K, (E.filter (fun a => v150Fits D C b a key)).card := by
  classical
  let P := ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij => ij.1 < ij.2))
  let A := fun ij : Fin 4 × Fin 4 => E.filter (fun a => ¬ v150Future D C b a ij.1 ∧ ¬ v150Future D C b a ij.2)
  let B := fun key : V150Key J K => E.filter (fun a => v150Fits D C b a key)
  have h : E ⊆ P.biUnion A ∪ (Finset.univ : Finset (V150Key J K)).biUnion B := by
    intro a ha
    rcases v150_classify D C b a with ⟨i,j,hij,hi,hj⟩ | ⟨key,hkey⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
        ⟨(i,j),by simp [P,hij],Finset.mem_filter.mpr ⟨ha,hi,hj⟩⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨key,Finset.mem_univ _,Finset.mem_filter.mpr ⟨ha,hkey⟩⟩))
  calc
    E.card ≤ (P.biUnion A ∪ (Finset.univ : Finset (V150Key J K)).biUnion B).card := Finset.card_le_card h
    _ ≤ (P.biUnion A).card + ((Finset.univ : Finset (V150Key J K)).biUnion B).card := Finset.card_union_le _ _
    _ ≤ _ := add_le_add Finset.card_biUnion_le Finset.card_biUnion_le

/-- Uncovered tuples are charged only to their missing core labels.
A residual-cover construction supplies the per-role bound; the union
bound does not require arbitrary ownership or disjoint residual sets. -/
theorem v150_uncovered_count {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (b : Fin J) (E : Finset V116Tuple) :
    (E.filter (fun a => ∃ i ∈ D.core, a i ∉ v150Own C b i)).card ≤
      ∑ i ∈ D.core, (E.filter (fun a => a i ∉ v150Own C b i)).card := by
  classical
  apply v150_cover_card _ D.core (fun i => E.filter (fun a => a i ∉ v150Own C b i))
  intro a ha
  obtain ⟨he,i,hi,hn⟩ := Finset.mem_filter.mp ha
  exact ⟨i,hi,Finset.mem_filter.mpr ⟨he,hn⟩⟩

/-- One missing-role charge is bounded by the corresponding residual
label set when the own cover and residual exhaust all ambient labels. -/
theorem v150_missing_residual {d J K : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (H : V116SparseHypotheses D Cres gap) (C : Fin J → Fin 4 → Fin K → Finset ℝ)
    (b : Fin J) (i : Fin 4) (hi : i ∈ D.core) (R : Finset ℝ) (s : ℤ) (hs : s ∈ D.scales)
    (hc : ∀ a ∈ D.labels i, a ∈ R ∨ a ∈ v150Own C b i) :
    ((D.tuples s).filter (fun a => a i ∉ v150Own C b i)).card ≤
      ((v124Restrict D (fun _ a => a i ∈ R)).count s) := by
  classical
  apply Finset.card_le_card
  intro a ha
  obtain ⟨he,hn⟩ := Finset.mem_filter.mp ha
  have hl := (H.tuple_labels s hs a he).1 i hi
  exact (v124_restrict_mem D _ s a).mpr ⟨he,(hc _ hl).resolve_right hn⟩

/-- Global uncovered-mass budget on the actual scale occurrences.
Each (block,core role) is charged once; overlaps only help. -/
theorem v150_global_uncovered {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (κ : ℝ)
    (hκ : 0 ≤ κ) (hrole : ∀ b, ∀ i ∈ D.core,
      (∑ s ∈ S b, (((D.tuples s).filter (fun a => a i ∉ v150Own C b i)).card:ℝ)) ≤ κ*D.M^2) :
    (∑ b : Fin J, ∑ s ∈ S b, (((D.tuples s).filter (fun a => ∃ i ∈ D.core,
      a i ∉ v150Own C b i)).card:ℝ)) ≤ 4*(J:ℝ)*κ*D.M^2 := by
  classical
  have hcardN : D.core.card ≤ 4 := by simpa using Finset.card_le_univ D.core
  have hcard : (D.core.card:ℝ) ≤ 4 := by exact_mod_cast hcardN
  calc
    _ ≤ ∑ b : Fin J, ∑ s ∈ S b, ∑ i ∈ D.core,
        (((D.tuples s).filter (fun a => a i ∉ v150Own C b i)).card:ℝ) := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro s _
      exact_mod_cast (v150_uncovered_count D C b (D.tuples s))
    _ = ∑ b : Fin J, ∑ i ∈ D.core, ∑ s ∈ S b,
        (((D.tuples s).filter (fun a => a i ∉ v150Own C b i)).card:ℝ) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ ≤ ∑ b : Fin J, ∑ i ∈ D.core, κ*D.M^2 := by
      apply Finset.sum_le_sum
      intro b _
      exact Finset.sum_le_sum (hrole b)
    _ = (J:ℝ)*(D.core.card:ℝ)*(κ*D.M^2) := by simp [mul_assoc]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hcard (show 0 ≤ (J:ℝ) by positivity)
      have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hκ (sq_nonneg D.M))
      nlinarith only [h']

end OpenAI086
