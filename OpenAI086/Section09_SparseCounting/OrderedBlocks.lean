import OpenAI086.Section09_SparseCounting.KeyRestriction

/-! V203: connect the actual greedy lists to finite block indexing.
The recursion processes from the right, so only the first block can be
unfinished; this is sufficient for the same uniform count. -/
namespace OpenAI086

theorem v203_mass_toFinset {A : Type*} [DecidableEq A] (w : A → ℝ)
    (xs : List A) (hn : xs.Nodup) : v126Mass w xs = ∑ a ∈ xs.toFinset, w a := by
  induction xs with
  | nil => simp [v126Mass]
  | cons a xs ih =>
    have h := List.nodup_cons.mp hn
    simp only [v126Mass,List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using h.1)]
    exact congrArg (fun x : ℝ => w a+x) (ih h.2)

theorem v203_flatten_mass {A : Type*} (w : A → ℝ) (bs : List (List A)) :
    v126Mass w bs.flatten = v126Mass (v126Mass w) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatten_cons,v126_mass_append]
    change v126Mass w b+v126Mass w bs.flatten = v126Mass w b+v126Mass (v126Mass w) bs
    rw [ih]

theorem v203_list_lower {A : Type*} (w : A → ℝ) (xs : List A) (c : ℝ)
    (h : ∀ a ∈ xs, c ≤ w a) : (xs.length:ℝ)*c ≤ v126Mass w xs := by
  induction xs with
  | nil => simp [v126Mass]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [v126Mass,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    linarith

theorem v203_list_mass_nonneg {A : Type*} (w : A → ℝ) (xs : List A)
    (h : ∀ a ∈ xs, 0 ≤ w a) : 0 ≤ v126Mass w xs := by
  simpa using v203_list_lower w xs 0 h

/-- The count of actual greedy blocks is independent of the number of scales. -/
theorem v203_counting_block_budget {d : ℕ} (D : V116ProgressionData d)
    (Cres gap α δ : ℝ) (H : V116SparseHypotheses D Cres gap)
    (hα : 0 < α) (hα1 : α ≤ 1) (hδ : δ ≤ α/2)
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) :
    ((v117CountingBlocks D α δ).length:ℝ) ≤ 3*D.L/α := by
  classical
  let w : ℤ → ℝ := fun s => D.count s
  let bs := v117CountingBlocks D α δ
  have hmass : v126Mass (v126Mass w) bs ≤ D.L*D.M^2 := by
    rw [← v203_flatten_mass]
    change v126Mass w (v117CountingBlocks D α δ).flatten ≤ _
    rw [v117_counting_blocks_flatten D α δ]
    rw [v203_mass_toFinset w _ (Finset.sort_nodup _ _)]
    simpa [w] using v117_sparse_total_mass D Cres H δ i j hi hj hij
  have htail := (v117_counting_blocks_mass D α δ (by linarith)).2
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one H.M_ge
  have hL : 1 ≤ D.L := H.L_ge
  have hcap : 0 < α*D.M^2/2 := by positivity
  cases he : bs with
  | nil =>
    change (bs.length:ℝ) ≤ _
    rw [he]
    simp only [List.length_nil,Nat.cast_zero]
    positivity
  | cons b ts =>
    have hb : 0 ≤ v126Mass w b := v203_list_mass_nonneg w b (fun _ _ => by positivity)
    have ht : (ts.length:ℝ)*(α*D.M^2/2) ≤ v126Mass (v126Mass w) ts := by
      apply v203_list_lower
      intro a ha
      have hc : a ∈ (v117CountingBlocks D α δ).tail := by change a ∈ bs.tail; rw [he]; exact ha
      have h := htail a hc
      change (α-δ)*D.M^2 < v126Mass w a at h
      nlinarith only [h,mul_le_mul_of_nonneg_right hδ (sq_nonneg D.M)]
    have hm := hmass
    rw [he] at hm
    change v126Mass w b+v126Mass (v126Mass w) ts ≤ _ at hm
    have hx : ((ts.length:ℝ)*α)*D.M^2 ≤ 2*D.L*D.M^2 := by nlinarith only [ht,hm,hb]
    have hstep := (mul_le_mul_right (show 0 < D.M^2 by positivity)).mp hx
    change (bs.length:ℝ) ≤ _
    rw [he,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply (le_div_iff₀ hα).mpr
    nlinarith only [hstep,hα1,hL]

/-- A strictly descending concatenation orders every pair of different
blocks, without needing an assumption on their individual lengths. -/
theorem v203_cross_order (a b : List ℤ) (h : (a++b).Pairwise (· > ·)) :
    ∀ x ∈ a, ∀ y ∈ b, y < x := by
  induction a with
  | nil => simp
  | cons u a ih =>
    have hp := List.pairwise_cons.mp h
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp.1 y (List.mem_append.mpr (Or.inr hy))
    · exact ih hp.2 x hx y hy

theorem v203_left_order (a b : List ℤ) (h : (a++b).Pairwise (· > ·)) :
    a.Pairwise (· > ·) := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hp := List.pairwise_cons.mp h
    apply List.pairwise_cons.mpr
    exact ⟨fun y hy => hp.1 y (List.mem_append.mpr (Or.inl hy)),ih hp.2⟩

theorem v203_right_order (a b : List ℤ) (h : (a++b).Pairwise (· > ·)) :
    b.Pairwise (· > ·) := by
  induction a with
  | nil => exact h
  | cons x a ih => exact ih (List.pairwise_cons.mp h).2

theorem v203_strict_of_sorted (xs : List ℤ) (h : xs.Pairwise (· ≥ ·)) (hn : xs.Nodup) :
    xs.Pairwise (· > ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    obtain ⟨hnhead,hntail⟩ := List.nodup_cons.mp hn
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih htail hntail⟩
    intro y hy
    have hne : x ≠ y := fun e => hnhead (e.symm ▸ hy)
    exact lt_of_le_of_ne (hhead y hy) (Ne.symm hne)

theorem v203_strict_nodup (xs : List ℤ) (h : xs.Pairwise (· > ·)) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hx => (lt_irrefl x) (hhead x hx),ih htail⟩

theorem v203_flatten_block_order (bs : List (List ℤ))
    (h : bs.flatten.Pairwise (· > ·)) :
    (∀ b ∈ bs, b.Pairwise (· > ·)) ∧
    bs.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, y < x) := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    change (a++bs.flatten).Pairwise (· > ·) at h
    obtain ⟨hb,hp⟩ := ih (v203_right_order a bs.flatten h)
    constructor
    · intro b hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact v203_left_order a bs.flatten h
      · exact hb b hmem
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hp⟩
      intro b hmem x hx y hy
      exact v203_cross_order a bs.flatten h x hx y (List.mem_flatten.mpr ⟨b,hmem,hy⟩)

/-- Actual blocks inherit strict descending order from the sparse scale list. -/
theorem v203_actual_block_order {d : ℕ} (D : V116ProgressionData d) (α δ : ℝ) :
    (∀ b ∈ v117CountingBlocks D α δ, b.Pairwise (· > ·)) ∧
    (v117CountingBlocks D α δ).Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, y < x) := by
  classical
  apply v203_flatten_block_order
  rw [v117_counting_blocks_flatten]
  exact v203_strict_of_sorted _ (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)

noncomputable def v203BlockSets {d : ℕ} (D : V116ProgressionData d) (α δ : ℝ)
    (b : Fin (v117CountingBlocks D α δ).length) : Finset ℤ :=
  ((v117CountingBlocks D α δ).get b).toFinset

/-- Every indexed block lies in the sparse scales and satisfies the mass cap. -/
theorem v203_indexed_block_cap {d : ℕ} (D : V116ProgressionData d) (α δ : ℝ) (hδα : δ ≤ α)
    (b : Fin (v117CountingBlocks D α δ).length) :
    v203BlockSets D α δ b ⊆ v117SparseScales D δ ∧
    (∑ s ∈ v203BlockSets D α δ b, (D.count s:ℝ)) ≤ α*D.M^2 := by
  classical
  let bs := v117CountingBlocks D α δ
  have hb : bs.get b ∈ bs := List.get_mem _ _
  have hn := v203_strict_nodup _ ((v203_actual_block_order D α δ).1 _ hb)
  constructor
  · intro s hs
    have hs' : s ∈ bs.flatten := List.mem_flatten.mpr ⟨bs.get b,hb,by simpa [v203BlockSets,bs] using hs⟩
    change s ∈ (v117CountingBlocks D α δ).flatten at hs'
    rw [v117_counting_blocks_flatten D α δ] at hs'
    simpa using hs'
  · change (∑ s ∈ (bs.get b).toFinset, (D.count s:ℝ)) ≤ _
    rw [← v203_mass_toFinset _ _ hn]
    exact (v117_counting_blocks_mass D α δ hδα).1 _ hb

/-- Padding a finite cover list by empty sets introduces no new labels. -/
noncomputable def v203Padded {A : Type*} (ps : List (Finset A)) (K : ℕ)
    (k : Fin K) : Finset A := if h : k.val < ps.length then ps.get ⟨k.val,h⟩ else ∅

theorem v203_padded_union {A : Type*} [DecidableEq A] (ps : List (Finset A)) (K : ℕ)
    (hK : ps.length ≤ K) (a : A) :
    (∃ k : Fin K, a ∈ v203Padded ps K k) ↔ ∃ P ∈ ps, a ∈ P := by
  classical
  constructor
  · rintro ⟨k,hk⟩
    unfold v203Padded at hk
    split at hk
    · exact ⟨_,List.get_mem _ _,hk⟩
    · simp at hk
  · rintro ⟨P,hP,ha⟩
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hP
    let j : Fin K := ⟨k.val,lt_of_lt_of_le k.isLt hK⟩
    refine ⟨j,?_⟩
    simpa [v203Padded,j,k.isLt,hk] using ha

/-- The indexed finite blocks retain the chronological order of the
actual list, so later block radii cannot exceed earlier block radii. -/
theorem v203_indexed_order {d : ℕ} (D : V116ProgressionData d) (α δ : ℝ)
    (b c : Fin (v117CountingBlocks D α δ).length) (hbc : b < c)
    (s t : ℤ) (hs : s ∈ v203BlockSets D α δ b) (ht : t ∈ v203BlockSets D α δ c) : t < s := by
  classical
  let bs := v117CountingBlocks D α δ
  have h := (v203_actual_block_order D α δ).2
  have hp : ∀ x ∈ bs.get b, ∀ y ∈ bs.get c, y < x := by
    change bs.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, y < x) at h
    first
    | exact (List.pairwise_iff_get.mp h) b c hbc
    | exact (List.pairwise_iff_getElem.mp h) b.val c.val b.isLt c.isLt hbc
    | exact?
  exact hp s (by simpa [v203BlockSets,bs] using hs) t (by simpa [v203BlockSets,bs] using ht)

theorem v203_indexed_disjoint {d : ℕ} (D : V116ProgressionData d) (α δ : ℝ)
    (b c : Fin (v117CountingBlocks D α δ).length) (hne : b ≠ c) :
    Disjoint (v203BlockSets D α δ b) (v203BlockSets D α δ c) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  rcases lt_or_gt_of_ne hne with h | h
  · exact (lt_irrefl s) (v203_indexed_order D α δ b c h s s hs ht)
  · exact (lt_irrefl s) (v203_indexed_order D α δ c b h s s ht hs)

/-- Every sparse scale appears in precisely one indexed block. -/
theorem v203_indexed_union {d : ℕ} (D : V116ProgressionData d) (α δ : ℝ) (hδα : δ ≤ α) :
    (Finset.univ.biUnion (v203BlockSets D α δ)) = v117SparseScales D δ := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hs
    exact (v203_indexed_block_cap D α δ hδα b).1 hb
  · intro hs
    have hf : s ∈ (v117CountingBlocks D α δ).flatten := by
      rw [v117_counting_blocks_flatten]
      simpa using hs
    obtain ⟨B,hB,hsB⟩ := List.mem_flatten.mp hf
    obtain ⟨b,hb⟩ := List.mem_iff_get.mp hB
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,by simpa [v203BlockSets,hb] using hsB⟩

/-- Actual finite partition mass, with no sum over extra scales. -/
theorem v203_indexed_mass {d : ℕ} (D : V116ProgressionData d) (α δ : ℝ) (hδα : δ ≤ α) :
    (∑ b : Fin (v117CountingBlocks D α δ).length, ∑ s ∈ v203BlockSets D α δ b, (D.count s:ℝ)) =
      ∑ s ∈ v117SparseScales D δ, (D.count s:ℝ) := by
  classical
  let S := v203BlockSets D α δ
  let T := v117SparseScales D δ
  have hsubset : ∀ b, S b ⊆ T := fun b => (v203_indexed_block_cap D α δ hδα b).1
  have he (b : Fin (v117CountingBlocks D α δ).length) :
      (∑ s ∈ S b, (D.count s:ℝ)) = ∑ s ∈ T, if s ∈ S b then (D.count s:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hf : T.filter (fun s => s ∈ S b) = S b := by
      ext s
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hs => ⟨hsubset b hs,hs⟩⟩
    rw [hf]
  calc
    _ = ∑ b : Fin (v117CountingBlocks D α δ).length, ∑ s ∈ T, if s ∈ S b then (D.count s:ℝ) else 0 :=
      Finset.sum_congr rfl (fun b _ => he b)
    _ = ∑ s ∈ T, ∑ b : Fin (v117CountingBlocks D α δ).length, if s ∈ S b then (D.count s:ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs' : s ∈ Finset.univ.biUnion S := by rw [v203_indexed_union D α δ hδα]; exact hs
      obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hs'
      let F := Finset.univ.filter (fun c => s ∈ S c)
      have hf : F = {b} := by
        ext c
        simp only [F,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        constructor
        · intro hc
          by_contra hne
          exact (Finset.disjoint_left.mp (v203_indexed_disjoint D α δ c b hne)) hc hb
        · rintro rfl; exact hb
      rw [← Finset.sum_filter]
      change (∑ c ∈ F, (D.count s:ℝ)) = _
      rw [hf]
      simp

end OpenAI086
