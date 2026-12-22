import OpenAI086.Manuscript.Lemma64

/-!
# Lemma 6.3 of the manuscript, deterministic part (pp. 41-43): the colour budget

For a fixed vertex `v` on a spatial path the file defines the selected data exactly as
in Section 6.2 (first marked primary round, cohort, least `l`, high round) and proves

* `data_changes`: they change at most `d₀^8` times along the path;
* `colour_antitone`, `colour_lt`: counter and metadata give a nonincreasing colour below
  `L = d₀^30`;
* `central_of_data`: when both markings succeed, `v` is a central vertex of a group in
  the sense of `Mask.Central`, so Lemma 6.4 applies to the constructed groups.

The probabilistic part is in `Lemma63Prob.lean`.
-/

namespace OpenAI086.Manuscript.Mask

open Finset
open scoped Classical

noncomputable section

/-! ### Counting changes along a path -/

section Changes

variable {α β γ : Type*}

/-- Number of changes of `F` between the times `a` and `b`. -/
def ch (F : ℕ → α) (a b : ℕ) : ℕ := ((Ico a b).filter fun s => F s ≠ F (s + 1)).card

theorem ch_split (F : ℕ → α) {a m b : ℕ} (h1 : a ≤ m) (h2 : m ≤ b) :
    ch F a b = ch F a m + ch F m b := by
  unfold ch
  rw [card_filter, card_filter, card_filter]
  exact (sum_Ico_consecutive _ h1 h2).symm

theorem ch_succ_le (F : ℕ → α) (a : ℕ) : ch F a (a + 1) ≤ 1 := by
  unfold ch
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ico]
  omega

theorem ch_eq_zero {F : ℕ → α} {a b : ℕ} (h : ∀ s, a ≤ s → s < b → F s = F (s + 1)) :
    ch F a b = 0 := by
  unfold ch
  rw [card_eq_zero]
  refine filter_eq_empty_iff.mpr fun s hs => ?_
  obtain ⟨h1, h2⟩ := mem_Ico.mp hs
  exact not_not.mpr (h s h1 h2)

theorem no_change {F : ℕ → α} {a b : ℕ} (h : ch F a b = 0) {s : ℕ} (h1 : a ≤ s)
    (h2 : s < b) : F s = F (s + 1) := by
  by_contra hne
  unfold ch at h
  rw [card_eq_zero] at h
  have hm : s ∈ (Ico a b).filter fun s => F s ≠ F (s + 1) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, h2⟩, hne⟩
  rw [h] at hm
  exact notMem_empty _ hm

theorem const_of_ch {F : ℕ → α} {a b : ℕ} (h : ch F a b = 0) (s : ℕ) (h1 : a ≤ s) :
    s ≤ b → F s = F a := by
  induction s, h1 using Nat.le_induction with
  | base => intro _; rfl
  | succ s hs ih =>
    intro h2
    rw [← no_change h hs (by omega)]
    exact ih (by omega)

/-- **Nested change count.**  If `F` changes at most `A` times and `G` changes at most `B`
times on every interval where `F` is constant, then the pair changes at most
`(A+1)(B+1) - 1` times. -/
theorem ch_pair (F : ℕ → α) (G : ℕ → β) (a B : ℕ) : ∀ (A b : ℕ), a ≤ b → ch F a b ≤ A →
    (∀ s t, a ≤ s → s ≤ t → t ≤ b → (∀ u, s ≤ u → u ≤ t → F u = F s) → ch G s t ≤ B) →
    ch (fun s => (F s, G s)) a b + 1 ≤ (A + 1) * (B + 1) := by
  -- a constant stretch of `F`
  have hconst : ∀ s t, ch F s t = 0 → (∀ u, s ≤ u → u ≤ t → F u = F s) →
      ch G s t ≤ B → ch (fun s => (F s, G s)) s t ≤ B := by
    intro s t h0 _ hG
    refine le_trans ?_ hG
    unfold ch
    refine card_le_card fun u hu => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨h1, fun he => h2 ?_⟩
    obtain ⟨h3, h4⟩ := mem_Ico.mp h1
    exact Prod.ext (no_change h0 h3 h4) he
  intro A
  induction A with
  | zero =>
    intro b hab hF hG
    have h0 : ch F a b = 0 := by omega
    have hc := const_of_ch h0
    have h := hconst a b h0 (fun u h1 h2 => hc u h1 h2)
      (hG a b le_rfl hab le_rfl fun u h1 h2 => hc u h1 h2)
    omega
  | succ A ih =>
    intro b hab hF hG
    by_cases h0 : ch F a b = 0
    · have hc := const_of_ch h0
      have h := hconst a b h0 (fun u h1 h2 => hc u h1 h2)
        (hG a b le_rfl hab le_rfl fun u h1 h2 => hc u h1 h2)
      have h1 : 1 * (B + 1) ≤ (A + 1 + 1) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · -- split at the last change
      have hne : ((Ico a b).filter fun s => F s ≠ F (s + 1)).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro he
        apply h0
        unfold ch
        rw [he, card_empty]
      obtain ⟨t, ht, hmax⟩ := exists_max_image _ (fun s => s) hne
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      obtain ⟨hat, htb⟩ := mem_Ico.mp ht1
      have hlast : ch F (t + 1) b = 0 := by
        refine ch_eq_zero fun s h1 h2 => ?_
        by_contra hs
        have h3 : s ≤ t := hmax s (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, h2⟩, hs⟩)
        omega
      have hone : ch F t (t + 1) = 1 := by
        have h1 := ch_succ_le F t
        have h2 : ch F t (t + 1) ≠ 0 := fun h => ht2 (no_change h le_rfl (Nat.lt_succ_self t))
        omega
      have e1 := ch_split F hat htb.le
      have e2 := ch_split F (Nat.le_succ t) htb
      have hbefore := ih t hat (by omega) fun s u h1 h2 h3 h4 => hG s u h1 h2 (by omega) h4
      have hc := const_of_ch hlast
      have hafter := hconst (t + 1) b hlast (fun u h1 h2 => hc u h1 h2)
        (hG (t + 1) b (by omega) htb le_rfl fun u h1 h2 => hc u h1 h2)
      have p1 := ch_split (fun s => (F s, G s)) hat htb.le
      have p2 := ch_split (fun s => (F s, G s)) (Nat.le_succ t) htb
      have p3 := ch_succ_le (fun s => (F s, G s)) t
      have e3 : (A + 1 + 1) * (B + 1) = (A + 1) * (B + 1) + (B + 1) := by ring
      omega

/-- A nondecreasing natural number that stays below `Λ` changes at most `Λ` times. -/
theorem ch_mono_bound {k : ℕ → ℕ} {a b Λ : ℕ} (hab : a ≤ b)
    (hk : ∀ s, a ≤ s → s < b → k s ≤ k (s + 1)) (hΛ : k b ≤ Λ) : ch k a b ≤ Λ := by
  have key : ∀ c, a ≤ c → c ≤ b → ch k a c + k a ≤ k c := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base =>
      intro _
      have h : ch k a a = 0 := ch_eq_zero fun s h1 h2 => by omega
      omega
    | succ c hc ih =>
      intro hcb
      have h1 := ih (by omega)
      have h2 := ch_split k hc (Nat.le_succ c)
      have h3 := ch_succ_le k c
      have h4 := hk c hc (by omega)
      by_cases h5 : k c = k (c + 1)
      · have h6 : ch k c (c + 1) = 0 := ch_eq_zero fun s h7 h8 => by
          have : s = c := by omega
          rw [this]
          exact h5
        have h7 : ch k a (c + 1) = ch k a c + ch k c (c + 1) := h2
        omega
      · have h7 : ch k a (c + 1) = ch k a c + ch k c (c + 1) := h2
        omega
  have h := key b hab le_rfl
  omega

/-- A quantity determined by finitely many others changes only when one of them does. -/
theorem ch_family {ι : Type*} (I : Finset ι) (k : ι → ℕ → β) (F : ℕ → α) {a b B : ℕ}
    (hdet : ∀ s, a ≤ s → s < b → (∀ i ∈ I, k i s = k i (s + 1)) → F s = F (s + 1))
    (hB : ∀ i ∈ I, ch (k i) a b ≤ B) : ch F a b ≤ I.card * B := by
  have hsub : ((Ico a b).filter fun s => F s ≠ F (s + 1)) ⊆
      I.biUnion fun i => (Ico a b).filter fun s => k i s ≠ k i (s + 1) := by
    intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.mp hs
    obtain ⟨h3, h4⟩ := mem_Ico.mp h1
    by_contra hno
    apply h2
    refine hdet s h3 h4 fun i hi => ?_
    by_contra hne
    exact hno (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨h1, hne⟩⟩)
  calc ch F a b ≤ (I.biUnion fun i => (Ico a b).filter fun s => k i s ≠ k i (s + 1)).card :=
        card_le_card hsub
    _ ≤ ∑ i ∈ I, ((Ico a b).filter fun s => k i s ≠ k i (s + 1)).card := card_biUnion_le
    _ ≤ I.card * B := by
        have h := sum_le_card_nsmul I
          (fun i => ((Ico a b).filter fun s => k i s ≠ k i (s + 1)).card) B hB
        rwa [smul_eq_mul] at h

end Changes

/-! ### Marked rounds -/

section Marked

/-- `w` wins round `ρ` at time `s` with score `g` and gap at least five. -/
def Win (P : ℕ → Finset ℕ) (sc : ℕ → ℕ → ℕ → ℤ) (ρ : ℕ) (g : ℤ) (w s : ℕ) : Prop :=
  w ∈ P s ∧ sc ρ s w = g ∧ ∀ x ∈ P s, x ≠ w → sc ρ s x ≤ g - 5

variable {P : ℕ → Finset ℕ} {sc : ℕ → ℕ → ℕ → ℤ} {a b : ℕ}

/-- A marked round with a fixed top score is one episode with one winner: once a rival has
destroyed the gap its score cannot decrease. -/
theorem win_persist (hP : ∀ s t, a ≤ s → s ≤ t → t ≤ b → P s ⊆ P t)
    (hsc : ∀ ρ s t w, a ≤ s → s ≤ t → t ≤ b → w ∈ P s → sc ρ s w ≤ sc ρ t w)
    {ρ : ℕ} {g : ℤ} {w w' s u t : ℕ} (h1 : a ≤ s) (h2 : s ≤ u) (h3 : u ≤ t) (h4 : t ≤ b)
    (hs : Win P sc ρ g w s) (ht : Win P sc ρ g w' t) : w = w' ∧ Win P sc ρ g w u := by
  obtain ⟨s1, s2, _⟩ := hs
  obtain ⟨t1, t2, t3⟩ := ht
  have hwt : w ∈ P t := hP s t h1 (h2.trans h3) h4 s1
  have hmono := hsc ρ s t w h1 (h2.trans h3) h4 s1
  have e : w = w' := by
    by_contra hne
    have := t3 w hwt hne
    omega
  subst e
  have hwu : w ∈ P u := hP s u h1 h2 (h3.trans h4) s1
  have k1 := hsc ρ s u w h1 h2 (h3.trans h4) s1
  have k2 := hsc ρ u t w (h1.trans h2) h3 h4 hwu
  refine ⟨rfl, hwu, by omega, fun x hx hxw => ?_⟩
  have k3 := hsc ρ u t x (h1.trans h2) h3 h4 hx
  have k4 := t3 x (hP u t (h1.trans h2) h3 h4 hx) hxw
  omega

/-- The marking table at time `s`, over the first `R` rounds. -/
def table (P : ℕ → Finset ℕ) (sc : ℕ → ℕ → ℕ → ℤ) (R s : ℕ) : ℕ → ℤ → ℕ → Prop :=
  fun ρ g w => ρ < R ∧ Win P sc ρ g w s

/-- Anything computed from the marking table changes at most `2 R (N+1)` times, if the
top scores lie in `[0,N]`. -/
theorem ch_table {γ : Type*} (S : (ℕ → ℤ → ℕ → Prop) → γ) (R N : ℕ)
    (hP : ∀ s t, a ≤ s → s ≤ t → t ≤ b → P s ⊆ P t)
    (hsc : ∀ ρ s t w, a ≤ s → s ≤ t → t ≤ b → w ∈ P s → sc ρ s w ≤ sc ρ t w)
    (hrange : ∀ ρ g w s, a ≤ s → s ≤ b → Win P sc ρ g w s → 0 ≤ g ∧ g ≤ N) :
    ch (fun s => S (table P sc R s)) a b ≤ (R * (N + 1)) * 2 := by
  -- ends and beginnings of episodes
  let Ed : ℕ × ℕ → Finset ℕ := fun i => (Ico a b).filter fun s =>
    ∃ w, Win P sc i.1 (i.2 : ℤ) w s ∧ ¬ Win P sc i.1 (i.2 : ℤ) w (s + 1)
  let St : ℕ × ℕ → Finset ℕ := fun i => (Ico a b).filter fun s =>
    ∃ w, ¬ Win P sc i.1 (i.2 : ℤ) w s ∧ Win P sc i.1 (i.2 : ℤ) w (s + 1)
  have hEd : ∀ i, (Ed i).card ≤ 1 := by
    intro i
    have key : ∀ s ∈ Ed i, ∀ t ∈ Ed i, ¬ s < t := by
      intro s hs t ht hst
      obtain ⟨hs1, w, hw1, hw2⟩ := mem_filter.mp hs
      obtain ⟨ht1, w', hw1', _⟩ := mem_filter.mp ht
      have hsI := mem_Ico.mp hs1
      have htI := mem_Ico.mp ht1
      exact hw2 (win_persist hP hsc hsI.1 (Nat.le_succ s) hst htI.2.le hw1 hw1').2
    refine card_le_one.mpr fun s hs t ht => ?_
    have h1 := key s hs t ht
    have h2 := key t ht s hs
    omega
  have hSt : ∀ i, (St i).card ≤ 1 := by
    intro i
    have key : ∀ s ∈ St i, ∀ t ∈ St i, ¬ s < t := by
      intro s hs t ht hst
      obtain ⟨hs1, w, _, hw2⟩ := mem_filter.mp hs
      obtain ⟨ht1, w', hw1', hw2'⟩ := mem_filter.mp ht
      have hsI := mem_Ico.mp hs1
      have htI := mem_Ico.mp ht1
      have h := win_persist hP hsc (hsI.1.trans (Nat.le_succ s)) hst (Nat.le_succ t) htI.2
        hw2 hw2'
      apply hw1'
      rw [← h.1]
      exact h.2
    refine card_le_one.mpr fun s hs t ht => ?_
    have h1 := key s hs t ht
    have h2 := key t ht s hs
    omega
  have hsub : ((Ico a b).filter fun s => S (table P sc R s) ≠ S (table P sc R (s + 1))) ⊆
      (range R ×ˢ range (N + 1)).biUnion fun i => Ed i ∪ St i := by
    intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.mp hs
    obtain ⟨h3, h4⟩ := mem_Ico.mp h1
    by_contra hno
    apply h2
    congr 1
    funext ρ g w
    refine propext ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · by_contra hw
      obtain ⟨g1, g2⟩ := hrange ρ g w s h3 h4.le h.2
      lift g to ℕ using g1
      refine hno (mem_biUnion.mpr ⟨(ρ, g), mem_product.mpr ⟨mem_range.mpr h.1,
        mem_range.mpr (by omega)⟩, mem_union_left _ (mem_filter.mpr ⟨h1, w, h.2, hw⟩)⟩)
    · by_contra hw
      obtain ⟨g1, g2⟩ := hrange ρ g w (s + 1) (by omega) h4 h.2
      lift g to ℕ using g1
      refine hno (mem_biUnion.mpr ⟨(ρ, g), mem_product.mpr ⟨mem_range.mpr h.1,
        mem_range.mpr (by omega)⟩, mem_union_right _ (mem_filter.mpr ⟨h1, w, hw, h.2⟩)⟩)
  calc ch (fun s => S (table P sc R s)) a b
      ≤ ((range R ×ˢ range (N + 1)).biUnion fun i => Ed i ∪ St i).card := card_le_card hsub
    _ ≤ ∑ i ∈ range R ×ˢ range (N + 1), (Ed i ∪ St i).card := card_biUnion_le
    _ ≤ (range R ×ˢ range (N + 1)).card * 2 := by
        have h := sum_le_card_nsmul (range R ×ˢ range (N + 1)) (fun i => (Ed i ∪ St i).card) 2
          fun i _ => (card_union_le _ _).trans (Nat.add_le_add (hEd i) (hSt i))
        rwa [smul_eq_mul] at h
    _ = (R * (N + 1)) * 2 := by rw [card_product, card_range, card_range]

/-- The first marked round, its score and its winner. -/
def pickFirst (W : ℕ → ℤ → ℕ → Prop) : Option (ℕ × ℤ × ℕ) :=
  if h : ∃ ρ, ∃ g w, W ρ g w then
    some (Nat.find h, (Nat.find_spec h).choose, (Nat.find_spec h).choose_spec.choose)
  else none

theorem pickFirst_spec {W : ℕ → ℤ → ℕ → Prop} {ρ : ℕ} {g : ℤ} {w : ℕ}
    (h : pickFirst W = some (ρ, g, w)) : W ρ g w := by
  unfold pickFirst at h
  split_ifs at h with hex
  have h1 := Option.some.inj h
  have e1 : Nat.find hex = ρ := congrArg Prod.fst h1
  have e2 : (Nat.find_spec hex).choose = g := congrArg (fun x => x.2.1) h1
  have e3 : (Nat.find_spec hex).choose_spec.choose = w := congrArg (fun x => x.2.2) h1
  have h2 := (Nat.find_spec hex).choose_spec.choose_spec
  rw [e3, e2, e1] at h2
  exact h2

end Marked

/-! ### Cohorts -/

section Cohorts

/-- The least `c` for which `i` and `j` lie in one dyadic block of length `2^c`. -/
def cohCode (i j : ℕ) : ℕ := sInf {c | i / 2 ^ c = j / 2 ^ c}

theorem cohCode_mem {i j N : ℕ} (hi : i < 2 ^ N) (hj : j < 2 ^ N) :
    cohCode i j ≤ N ∧ i / 2 ^ cohCode i j = j / 2 ^ cohCode i j := by
  have hN : N ∈ {c | i / 2 ^ c = j / 2 ^ c} := by
    show i / 2 ^ N = j / 2 ^ N
    rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj]
  exact ⟨Nat.sInf_le hN, Nat.sInf_mem ⟨N, hN⟩⟩

/-- For a fixed winner the block only grows with the list. -/
theorem cohCode_mono {i j j' N : ℕ} (hij : i ≤ j) (hj : j ≤ j') (hN : j' < 2 ^ N) :
    cohCode i j ≤ cohCode i j' := by
  have h := (cohCode_mem (i := i) (N := N) (by omega) hN).2
  refine Nat.sInf_le ?_
  show i / 2 ^ cohCode i j' = j / 2 ^ cohCode i j'
  have h1 : i / 2 ^ cohCode i j' ≤ j / 2 ^ cohCode i j' := Nat.div_le_div_right hij
  have h2 : j / 2 ^ cohCode i j' ≤ j' / 2 ^ cohCode i j' := Nat.div_le_div_right hj
  omega

theorem cohCode_zero {i j N : ℕ} (hi : i < 2 ^ N) (hj : j < 2 ^ N) (h : cohCode i j = 0) :
    j = i := by
  have h1 := (cohCode_mem hi hj).2
  rw [h, pow_zero, Nat.div_one, Nat.div_one] at h1
  exact h1.symm

/-- The defining property of the cohort block: `i` in the lower and `j` in the upper half. -/
theorem cohCode_succ {i j N e : ℕ} (hij : i ≤ j) (hj : j < 2 ^ N) (h : cohCode i j = e + 1) :
    i / 2 ^ e = 2 * (i / 2 ^ (e + 1)) ∧ j / 2 ^ e = 2 * (i / 2 ^ (e + 1)) + 1 := by
  have h1 := (cohCode_mem (i := i) (N := N) (by omega) hj).2
  rw [h] at h1
  have hne : i / 2 ^ e ≠ j / 2 ^ e := by
    intro he
    have h2 : cohCode i j ≤ e := Nat.sInf_le he
    omega
  have hle : i / 2 ^ e ≤ j / 2 ^ e := Nat.div_le_div_right hij
  have e1 : i / 2 ^ (e + 1) = i / 2 ^ e / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 : j / 2 ^ (e + 1) = j / 2 ^ e / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [e1, e2] at h1
  rw [e1]
  omega

end Cohorts

/-! ### Floor logarithm to base `3/2` -/

section BallLogs

def flog32 (c : ℕ) : ℕ := ⌊Real.logb (3 / 2) (c : ℝ)⌋₊

theorem flog32_mono {c c' : ℕ} (h : c ≤ c') : flog32 c ≤ flog32 c' := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · have : flog32 c = 0 := by
      rw [h0]
      simp [flog32]
    omega
  · have hc : (0 : ℝ) < c := by exact_mod_cast h0
    exact Nat.floor_le_floor
      (Real.logb_le_logb_of_le (by norm_num) hc (by exact_mod_cast h))

theorem flog32_lt {c N : ℕ} (hc : 1 ≤ c) (h : (c : ℝ) < (3 / 2 : ℝ) ^ N) : flog32 c < N := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h1 : Real.logb (3 / 2) (c : ℝ) < N := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hc', Real.rpow_natCast]
    exact h
  exact (Nat.floor_lt (Real.logb_nonneg (by norm_num) hc1)).mpr h1

theorem flog32_spec {c : ℕ} (hc : 1 ≤ c) :
    (3 / 2 : ℝ) ^ flog32 c ≤ c ∧ (c : ℝ) < (3 / 2 : ℝ) ^ (flog32 c + 1) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h0 : 0 ≤ Real.logb (3 / 2) (c : ℝ) := Real.logb_nonneg (by norm_num) hc1
  constructor
  · have h1 : ((flog32 c : ℕ) : ℝ) ≤ Real.logb (3 / 2) (c : ℝ) := Nat.floor_le h0
    rw [Real.le_logb_iff_rpow_le (by norm_num) hc', Real.rpow_natCast] at h1
    exact h1
  · have h1 : Real.logb (3 / 2) (c : ℝ) < ((flog32 c + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hc', Real.rpow_natCast] at h1
    exact h1

/-- A nondecreasing sequence below `N - 1` repeats a value before `N`. -/
theorem exists_repeat {k : ℕ → ℕ} {N : ℕ} (hN : 2 ≤ N)
    (hk : ∀ l, 1 ≤ l → l < N → k l ≤ k (l + 1)) (hb : k N < N - 1) :
    ∃ l, 1 ≤ l ∧ l < N ∧ k l = k (l + 1) := by
  by_contra hno
  have key : ∀ l, 1 ≤ l → l ≤ N → l - 1 ≤ k l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => intro _; omega
    | succ l hl ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hk l hl (by omega)
      have h3 : k l ≠ k (l + 1) := fun he => hno ⟨l, hl, by omega, he⟩
      omega
  have h := key N (by omega) le_rfl
  omega

end BallLogs

/-! ### The selected data of one vertex -/

section Data

variable {τ : Type*} (p : PathData τ) (v : ℕ) (s0 : ℤ)

/-- Present vertices at time `n`, i.e. at depth `s₀ + n`. -/
def pres (n : ℕ) : Finset ℕ := Icc 1 (p.size (s0 + n))

/-- Primary scores. -/
def score1 (ρ n w : ℕ) : ℤ := (p.D ρ w : ℤ) - ⌊p.d (s0 + n) (p.tag w) (p.tag v) / p.b1⌋

/-- First marked primary round, score, winner. -/
def prim (n : ℕ) : Option (ℕ × ℤ × ℕ) :=
  pickFirst (table (pres p s0) (score1 p v s0) p.d0 n)

/-- The cohort code for the current primary winner. -/
def coh (n : ℕ) : ℕ :=
  match prim p v s0 n with
  | none => 0
  | some x => cohCode x.2.2 (p.size (s0 + n))

/-- The frozen context determined by primary data and cohort; the entries `n`, `hround`,
`g2`, `a` are not used by the profiles and metrics. -/
def ctx (x : Option (ℕ × ℤ × ℕ)) (c l : ℕ) : GroupData :=
  let y : ℕ × ℤ × ℕ := x.getD (0, 0, 0)
  { col := { round := y.1, g := y.2.1, level := if c = 0 then none else some (c - 1),
             l := l, n := 0, hround := 0, g2 := 0 }
    z := y.2.2
    a := 0
    block := if c = 0 then 0 else y.2.2 / 2 ^ c }

/-- Floor logarithms of the ball cardinalities in a context. -/
def ballLog (x : Option (ℕ × ℤ × ℕ)) (c n l : ℕ) : ℕ :=
  flog32 (ball p (ctx x c 0) l (p.R l) v (s0 + n)).card

/-- The least `l < d₀` with equal logarithms, and the common value. -/
def leastL (N : ℕ) (k : ℕ → ℕ) : ℕ × ℕ :=
  if h : ∃ l, 1 ≤ l ∧ l < N ∧ k l = k (l + 1) then (Nat.find h, k (Nat.find h)) else (1, 0)

def selL (n : ℕ) : ℕ × ℕ := leastL p.d0 (ballLog p v s0 (prim p v s0 n) (coh p v s0 n) n)

/-- High scores in a context with selected `l`. -/
def score2 (x : Option (ℕ × ℤ × ℕ)) (c l : ℕ) (ρ _n w : ℕ) : ℤ :=
  (p.E ρ w : ℤ) - ⌊dm p (ctx x c 0) (l + 1) (p.tag w) (p.tag v) / p.b2⌋

/-- First marked high round, score, winner. -/
def high (n : ℕ) : Option (ℕ × ℤ × ℕ) :=
  pickFirst (table (pres p s0)
    (score2 p v (prim p v s0 n) (coh p v s0 n) (selL p v s0 n).1) p.d0 n)

/-- All selected data. -/
def data (n : ℕ) :
    ((Option (ℕ × ℤ × ℕ) × ℕ) × (ℕ × ℕ)) × Option (ℕ × ℤ × ℕ) :=
  (((prim p v s0 n, coh p v s0 n), selL p v s0 n), high p v s0 n)

variable {p v s0}

theorem pres_mono {s t : ℕ} (h : s ≤ t) : pres p s0 s ⊆ pres p s0 t := by
  have h1 : s0 + (s : ℤ) ≤ s0 + (t : ℤ) := by
    have : (s : ℤ) ≤ (t : ℤ) := by exact_mod_cast h
    linarith
  intro w hw
  unfold pres at hw ⊢
  exact mem_of_le h1 hw

theorem leastL_lt {N : ℕ} (hN : 2 ≤ N) (k : ℕ → ℕ) :
    1 ≤ (leastL N k).1 ∧ (leastL N k).1 < N := by
  unfold leastL
  split_ifs with h
  · exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1⟩
  · exact ⟨le_rfl, by show 1 < N; omega⟩

/-- The range of a marked score: the vertex itself is a competitor. -/
theorem win_range {sc : ℕ → ℕ → ℕ → ℤ} {P : ℕ → Finset ℕ} {N : ℕ} {ρ : ℕ} {g : ℤ} {w s : ℕ}
    (hv : v ∈ P s) (h0 : 0 ≤ sc ρ s v) (hle : ∀ x, sc ρ s x ≤ N) (h : Win P sc ρ g w s) :
    0 ≤ g ∧ g ≤ N := by
  obtain ⟨_, h2, h3⟩ := h
  refine ⟨?_, h2 ▸ hle w⟩
  by_cases e : v = w
  · rw [e, h2] at h0
    exact h0
  · have := h3 v hv e
    omega

theorem score1_mono (ρ : ℕ) {s t : ℕ} (h : s ≤ t) (w : ℕ) :
    score1 p v s0 ρ s w ≤ score1 p v s0 ρ t w := by
  have h1 : s0 + (s : ℤ) ≤ s0 + (t : ℤ) := by
    have : (s : ℤ) ≤ (t : ℤ) := by exact_mod_cast h
    linarith
  have h2 := div_le_div_of_nonneg_right (p.d_anti _ _ (p.tag w) (p.tag v) h1) (b1_pos (p := p)).le
  have h3 := Int.floor_le_floor h2
  unfold score1
  linarith

theorem score1_self (ρ n : ℕ) : 0 ≤ score1 p v s0 ρ n v := by
  unfold score1
  rw [p.d_self, zero_div, Int.floor_zero, sub_zero]
  exact Int.natCast_nonneg _

theorem score1_le (ρ n x : ℕ) : score1 p v s0 ρ n x ≤ (p.d0 : ℤ) := by
  have h1 : 0 ≤ ⌊p.d (s0 + n) (p.tag x) (p.tag v) / p.b1⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (p.d_nonneg _ _ _) b1_pos.le)
  have h2 : (p.D ρ x : ℤ) ≤ (p.d0 : ℤ) := by exact_mod_cast p.D_le ρ x
  unfold score1
  linarith

theorem score2_self (x : Option (ℕ × ℤ × ℕ)) (c l ρ n : ℕ) : 0 ≤ score2 p v x c l ρ n v := by
  unfold score2
  rw [dm_self, zero_div, Int.floor_zero, sub_zero]
  exact Int.natCast_nonneg _

theorem score2_le (x : Option (ℕ × ℤ × ℕ)) (c : ℕ) {l : ℕ} (hl : l + 1 ≤ p.d0) (ρ n y : ℕ) :
    score2 p v x c l ρ n y ≤ (p.d0 : ℤ) := by
  have h1 : 0 ≤ ⌊dm p (ctx x c 0) (l + 1) (p.tag y) (p.tag v) / p.b2⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (dm_nonneg hl _ _) b2_pos.le)
  have h2 : (p.E ρ y : ℤ) ≤ (p.d0 : ℤ) := by exact_mod_cast p.E_le ρ y
  unfold score2
  linarith

variable (hv : v ∈ pres p s0 0)
  -- `d₀` exceeds the range of the ball logarithms; it follows from `d₀ ≥ 1000 log(2D)`
  (hsize : ∀ s, (p.size s : ℝ) < (3 / 2 : ℝ) ^ (p.d0 - 2))

include hsize in
theorem size_lt_two_pow (s : ℤ) : p.size s < 2 ^ p.d0 := by
  have h1 : (3 / 2 : ℝ) ^ (p.d0 - 2) ≤ 2 ^ (p.d0 - 2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (2 : ℝ) ^ (p.d0 - 2) ≤ 2 ^ p.d0 := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h3 := (hsize s).trans_le (h1.trans h2)
  exact_mod_cast h3

include hv in
/-- Primary data: at most `2 d₀ (d₀+1)` changes. -/
theorem prim_changes (b : ℕ) : ch (prim p v s0) 0 b ≤ (p.d0 * (p.d0 + 1)) * 2 :=
  ch_table pickFirst p.d0 p.d0 (fun _ _ _ h _ => pres_mono h)
    (fun ρ _ _ w _ h _ _ => score1_mono ρ h w)
    (fun ρ _ _ s _ _ hw => win_range (pres_mono (Nat.zero_le s) hv) (score1_self ρ s)
      (score1_le ρ s) hw)

include hsize in
/-- Within one primary episode there are at most `d₀` cohort changes. -/
theorem coh_changes {s t : ℕ} (hst : s ≤ t)
    (hc : ∀ u, s ≤ u → u ≤ t → prim p v s0 u = prim p v s0 s) :
    ch (coh p v s0) s t ≤ p.d0 := by
  have hval : ∀ u, s ≤ u → u ≤ t → ∀ ρ g z, prim p v s0 s = some (ρ, g, z) →
      coh p v s0 u = cohCode z (p.size (s0 + u)) ∧ z ≤ p.size (s0 + u) := by
    intro u h1 h2 ρ g z hz
    have hu := (hc u h1 h2).trans hz
    refine ⟨by unfold coh; simp only [hu], ?_⟩
    have hw := (pickFirst_spec hu).2.1
    exact (mem_Icc.mp hw).2
  rcases hprim : prim p v s0 s with _ | ⟨ρ, g, z⟩
  · have h : ch (coh p v s0) s t = 0 := by
      refine ch_eq_zero fun u h1 h2 => ?_
      have e1 := (hc u h1 h2.le).trans hprim
      have e2 := (hc (u + 1) (by omega) h2).trans hprim
      unfold coh
      simp only [e1, e2]
    omega
  · refine ch_mono_bound hst (fun u h1 h2 => ?_) ?_
    · obtain ⟨e1, z1⟩ := hval u h1 h2.le ρ g z hprim
      obtain ⟨e2, _⟩ := hval (u + 1) (by omega) h2 ρ g z hprim
      rw [e1, e2]
      refine cohCode_mono z1 (p.size_mono ?_) (size_lt_two_pow hsize _)
      push_cast
      linarith
    · obtain ⟨e1, z1⟩ := hval t hst le_rfl ρ g z hprim
      rw [e1]
      have h := size_lt_two_pow hsize (s0 + t)
      exact (cohCode_mem (lt_of_le_of_lt z1 h) h).1

theorem ball_mono (G : GroupData) (l : ℕ) (r : ℝ) {s t : ℤ} (h : s ≤ t) :
    ball p G l r v s ⊆ ball p G l r v t := by
  intro w hw
  obtain ⟨h1, h2⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_of_le h h1, h2⟩

include hv hsize in
/-- Every ball contains `v`, so its cardinality is in the range of the logarithm. -/
theorem ball_card (G : GroupData) (l : ℕ) (n : ℕ) :
    1 ≤ (ball p G l (p.R l) v (s0 + n)).card ∧
      ((ball p G l (p.R l) v (s0 + n)).card : ℝ) < (3 / 2 : ℝ) ^ (p.d0 - 2) := by
  constructor
  · refine card_pos.mpr ⟨v, mem_filter.mpr ⟨pres_mono (Nat.zero_le n) hv, ?_⟩⟩
    rw [dm_self]
    have h0 := d0_pos (p := p)
    have hb := b2_pos (p := p)
    unfold PathData.R
    positivity
  · refine lt_of_le_of_lt ?_ (hsize (s0 + n))
    have h1 : (ball p G l (p.R l) v (s0 + n)).card ≤ p.size (s0 + n) := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    exact_mod_cast h1

include hv hsize in
/-- Within one cohort the selected `(l,n)` changes at most `d₀²` times. -/
theorem selL_changes {s t : ℕ} (hst : s ≤ t)
    (hc : ∀ u, s ≤ u → u ≤ t → (prim p v s0 u, coh p v s0 u) = (prim p v s0 s, coh p v s0 s)) :
    ch (selL p v s0) s t ≤ p.d0 * p.d0 := by
  set x := prim p v s0 s
  set c := coh p v s0 s
  have hsel : ∀ u, s ≤ u → u ≤ t → selL p v s0 u = leastL p.d0 (ballLog p v s0 x c u) := by
    intro u h1 h2
    have h := hc u h1 h2
    have e1 : prim p v s0 u = x := congrArg Prod.fst h
    have e2 : coh p v s0 u = c := congrArg Prod.snd h
    unfold selL
    rw [e1, e2]
  suffices hmain : (∀ u, s ≤ u → u < t → (∀ l ∈ Icc 1 p.d0,
      ballLog p v s0 x c u l = ballLog p v s0 x c (u + 1) l) →
        selL p v s0 u = selL p v s0 (u + 1)) ∧
      ∀ l ∈ Icc 1 p.d0, ch (fun u => ballLog p v s0 x c u l) s t ≤ p.d0 by
    have h := ch_family (Icc 1 p.d0) (fun l u => ballLog p v s0 x c u l) (selL p v s0)
      (a := s) (b := t) (B := p.d0) hmain.1 hmain.2
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
  constructor
  · intro u h1 h2 hall
    rw [hsel u h1 h2.le, hsel (u + 1) (by omega) h2]
    -- `leastL` only looks at the indices `1, ..., d₀`
    have heq : ∀ l, 1 ≤ l → l ≤ p.d0 → ballLog p v s0 x c u l = ballLog p v s0 x c (u + 1) l :=
      fun l h3 h4 => hall l (mem_Icc.mpr ⟨h3, h4⟩)
    have hpred : (fun l => 1 ≤ l ∧ l < p.d0 ∧
        ballLog p v s0 x c u l = ballLog p v s0 x c u (l + 1)) =
        fun l => 1 ≤ l ∧ l < p.d0 ∧
        ballLog p v s0 x c (u + 1) l = ballLog p v s0 x c (u + 1) (l + 1) := by
      funext l
      refine propext ⟨fun h3 => ⟨h3.1, h3.2.1, ?_⟩, fun h3 => ⟨h3.1, h3.2.1, ?_⟩⟩
      · rw [← heq l h3.1 h3.2.1.le, ← heq (l + 1) (by omega) h3.2.1]
        exact h3.2.2
      · rw [heq l h3.1 h3.2.1.le, heq (l + 1) (by omega) h3.2.1]
        exact h3.2.2
    unfold leastL
    by_cases hex : ∃ l, 1 ≤ l ∧ l < p.d0 ∧
        ballLog p v s0 x c u l = ballLog p v s0 x c u (l + 1)
    · have hex' : ∃ l, 1 ≤ l ∧ l < p.d0 ∧
          ballLog p v s0 x c (u + 1) l = ballLog p v s0 x c (u + 1) (l + 1) := by
        obtain ⟨l, hl⟩ := hex
        exact ⟨l, (congrFun hpred l).mp hl⟩
      have efind : Nat.find hex = Nat.find hex' := by
        refine le_antisymm ?_ ?_
        · exact Nat.find_min' hex ((congrFun hpred _).mpr (Nat.find_spec hex'))
        · exact Nat.find_min' hex' ((congrFun hpred _).mp (Nat.find_spec hex))
      rw [dif_pos hex, dif_pos hex', ← efind,
        heq (Nat.find hex) (Nat.find_spec hex).1 (Nat.find_spec hex).2.1.le]
    · have hex' : ¬ ∃ l, 1 ≤ l ∧ l < p.d0 ∧
          ballLog p v s0 x c (u + 1) l = ballLog p v s0 x c (u + 1) (l + 1) := by
        rintro ⟨l, hl⟩
        exact hex ⟨l, (congrFun hpred l).mpr hl⟩
      rw [dif_neg hex, dif_neg hex']
  · intro l _
    refine ch_mono_bound hst (fun u _ _ => ?_) ?_
    · refine flog32_mono (card_le_card (ball_mono _ _ _ ?_))
      push_cast
      linarith
    · obtain ⟨h1, h2⟩ := ball_card hv hsize (ctx x c 0) l t
      have h3 := flog32_lt h1 h2
      show flog32 _ ≤ p.d0
      omega

include hv in
/-- Within one ball epoch the high metric is fixed; at most `2 d₀ (d₀+1)` changes. -/
theorem high_changes {s t : ℕ}
    (hc : ∀ u, s ≤ u → u ≤ t →
      ((prim p v s0 u, coh p v s0 u), selL p v s0 u) =
        ((prim p v s0 s, coh p v s0 s), selL p v s0 s)) :
    ch (high p v s0) s t ≤ (p.d0 * (p.d0 + 1)) * 2 := by
  set x := prim p v s0 s
  set c := coh p v s0 s
  set l := (selL p v s0 s).1 with hl
  have hd : 2 ≤ p.d0 := le_trans (by norm_num) p.d0_large
  have hl1 : l + 1 ≤ p.d0 := (leastL_lt hd _).2
  have hval : ∀ u, s ≤ u → u ≤ t →
      high p v s0 u = pickFirst (table (pres p s0) (score2 p v x c l) p.d0 u) := by
    intro u h1 h2
    have h := hc u h1 h2
    have e1 : prim p v s0 u = x := congrArg (fun y => y.1.1) h
    have e2 : coh p v s0 u = c := congrArg (fun y => y.1.2) h
    have e3 : (selL p v s0 u).1 = l := congrArg (fun y => y.2.1) h
    unfold high
    rw [e1, e2, e3]
  have hbound := ch_table (P := pres p s0) (sc := score2 p v x c l) (a := s) (b := t)
    pickFirst p.d0 p.d0 (fun _ _ _ h _ => pres_mono h) (fun _ _ _ _ _ _ _ _ => le_rfl)
    (fun ρ _ _ u _ _ hw => win_range (pres_mono (Nat.zero_le u) hv) (score2_self x c l ρ u)
      (score2_le x c hl1 ρ u) hw)
  refine le_trans (le_of_eq ?_) hbound
  unfold ch
  congr 1
  refine filter_congr fun u hu => ?_
  obtain ⟨h1, h2⟩ := mem_Ico.mp hu
  rw [hval u h1 h2.le, hval (u + 1) (by omega) h2]

/-- The arithmetic behind `d₀^8`. -/
theorem budget_arith {d : ℕ} (hd : 36 ≤ d) :
    ((((d * (d + 1)) * 2 + 1) * (d + 1)) * (d * d + 1)) * ((d * (d + 1)) * 2 + 1) ≤ d ^ 8 := by
  have h1 : (d * (d + 1)) * 2 + 1 ≤ 3 * (d * d) := by nlinarith
  have h2 : d + 1 ≤ 2 * d := by omega
  have h3 : d * d + 1 ≤ 2 * (d * d) := by nlinarith
  calc ((((d * (d + 1)) * 2 + 1) * (d + 1)) * (d * d + 1)) * ((d * (d + 1)) * 2 + 1)
      ≤ (((3 * (d * d)) * (2 * d)) * (2 * (d * d))) * (3 * (d * d)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h1
    _ = 36 * d ^ 7 := by ring
    _ ≤ d * d ^ 7 := Nat.mul_le_mul_right _ hd
    _ = d ^ 8 := by ring

include hv hsize in
/-- **Lemma 6.3, change bound.**  All selected data of a vertex, both winning identities
included, change at most `d₀^8` times on a path. -/
theorem data_changes (hd : 36 ≤ p.d0) (b : ℕ) : ch (data p v s0) 0 b + 1 ≤ p.d0 ^ 8 := by
  have c1 : ch (fun s => (prim p v s0 s, coh p v s0 s)) 0 b + 1 ≤
      ((p.d0 * (p.d0 + 1)) * 2 + 1) * (p.d0 + 1) :=
    ch_pair (prim p v s0) (coh p v s0) 0 p.d0 _ b (Nat.zero_le b) (prim_changes hv b)
      fun s t _ hst _ hc => coh_changes hsize hst hc
  obtain ⟨X, hX⟩ : ∃ X, X + 1 = ((p.d0 * (p.d0 + 1)) * 2 + 1) * (p.d0 + 1) :=
    ⟨((p.d0 * (p.d0 + 1)) * 2 + 1) * (p.d0 + 1) - 1,
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  have c2 : ch (fun s => ((prim p v s0 s, coh p v s0 s), selL p v s0 s)) 0 b + 1 ≤
      (X + 1) * (p.d0 * p.d0 + 1) :=
    ch_pair (fun s => (prim p v s0 s, coh p v s0 s)) (selL p v s0) 0 (p.d0 * p.d0) X b
      (Nat.zero_le b) (by omega) fun s t _ hst _ hc => selL_changes hv hsize hst hc
  obtain ⟨Y, hY⟩ : ∃ Y, Y + 1 = (X + 1) * (p.d0 * p.d0 + 1) :=
    ⟨(X + 1) * (p.d0 * p.d0 + 1) - 1,
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  have c3 : ch (data p v s0) 0 b + 1 ≤ (Y + 1) * ((p.d0 * (p.d0 + 1)) * 2 + 1) :=
    ch_pair (fun s => ((prim p v s0 s, coh p v s0 s), selL p v s0 s)) (high p v s0) 0
      ((p.d0 * (p.d0 + 1)) * 2) Y b (Nat.zero_le b) (by omega)
      fun s t _ _ _ hc => high_changes hv hc
  rw [hY, hX] at c3
  exact c3.trans (budget_arith hd)

/-! ### Colours -/

variable (p v s0)

/-- One metadata digit in base `d₀ + 2`; the value `d₀ + 1` is the placeholder. -/
def digit (y : ℕ) : ℕ := min y (p.d0 + 1)

/-- The seven metadata coordinates: primary round and score, cohort level, `l`, `n`,
high round and high score. -/
def metaDigits (n : ℕ) : List ℕ :=
  [match prim p v s0 n with | none => p.d0 + 1 | some x => digit p x.1,
   match prim p v s0 n with | none => p.d0 + 1 | some x => digit p x.2.1.toNat,
   digit p (coh p v s0 n), digit p (selL p v s0 n).1, digit p (selL p v s0 n).2,
   match high p v s0 n with | none => p.d0 + 1 | some x => digit p x.1,
   match high p v s0 n with | none => p.d0 + 1 | some x => digit p x.2.1.toNat]

def metaCode (n : ℕ) : ℕ := Nat.ofDigits (p.d0 + 2) (metaDigits p v s0 n)

/-- The change counter comes first, the metadata second. -/
def colour (n : ℕ) : ℕ :=
  (p.d0 ^ 8 - ch (data p v s0) 0 n) * (p.d0 + 2) ^ 7 + metaCode p v s0 n

variable {p v s0}

theorem digit_lt (y : ℕ) : digit p y < p.d0 + 2 := by
  unfold digit
  omega

theorem metaDigits_lt (n : ℕ) : ∀ y ∈ metaDigits p v s0 n, y < p.d0 + 2 := by
  have hp : p.d0 + 1 < p.d0 + 2 := Nat.lt_succ_self _
  intro y hy
  unfold metaDigits at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · split
    · exact hp
    · exact digit_lt _
  · split
    · exact hp
    · exact digit_lt _
  · exact digit_lt _
  · exact digit_lt _
  · exact digit_lt _
  · split
    · exact hp
    · exact digit_lt _
  · split
    · exact hp
    · exact digit_lt _

theorem metaCode_lt (n : ℕ) : metaCode p v s0 n < (p.d0 + 2) ^ 7 :=
  Nat.ofDigits_lt_base_pow_length (by omega) (metaDigits_lt n)

/-- The metadata are a function of the data. -/
theorem metaCode_congr {n n' : ℕ} (h : data p v s0 n = data p v s0 n') :
    metaCode p v s0 n = metaCode p v s0 n' := by
  have e1 : prim p v s0 n = prim p v s0 n' := congrArg (fun y => y.1.1.1) h
  have e2 : coh p v s0 n = coh p v s0 n' := congrArg (fun y => y.1.1.2) h
  have e3 : selL p v s0 n = selL p v s0 n' := congrArg (fun y => y.1.2) h
  have e4 : high p v s0 n = high p v s0 n' := congrArg (fun y => y.2) h
  unfold metaCode metaDigits
  rw [e1, e2, e3, e4]

include hv hsize in
/-- **Lemma 6.3, monotonicity.**  The colour of a vertex is nonincreasing along a path. -/
theorem colour_antitone (hd : 36 ≤ p.d0) : Antitone (colour p v s0) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h1 := ch_split (data p v s0) (Nat.zero_le n) (Nat.le_succ n)
  have h2 := data_changes hv hsize hd (n + 1)
  have h1' : ch (data p v s0) 0 (n + 1) =
      ch (data p v s0) 0 n + ch (data p v s0) n (n + 1) := h1
  unfold colour
  by_cases h : data p v s0 n = data p v s0 (n + 1)
  · have h3 : ch (data p v s0) n (n + 1) = 0 := ch_eq_zero fun s h4 h5 => by
      have e : s = n := by omega
      rw [e]
      exact h
    rw [h1', h3, add_zero, metaCode_congr h]
  · have h3 : ch (data p v s0) n (n + 1) ≠ 0 := fun h0 =>
      h (no_change h0 le_rfl (Nat.lt_succ_self n))
    have h4 := ch_succ_le (data p v s0) n
    have h5 : ch (data p v s0) 0 (n + 1) = ch (data p v s0) 0 n + 1 := by omega
    obtain ⟨u, hu⟩ : ∃ u, p.d0 ^ 8 - ch (data p v s0) 0 n = u + 1 :=
      ⟨p.d0 ^ 8 - ch (data p v s0) 0 n - 1, by omega⟩
    have hu' : p.d0 ^ 8 - ch (data p v s0) 0 (n + 1) = u := by omega
    have h6 := metaCode_lt (p := p) (v := v) (s0 := s0) (n + 1)
    rw [hu, hu', Nat.add_mul, Nat.one_mul]
    omega

/-- **Lemma 6.3, number of colours.**  All colours are below `L = d₀^30`. -/
theorem colour_lt (hd : 36 ≤ p.d0) (n : ℕ) : colour p v s0 n < p.d0 ^ 30 := by
  have h1 := metaCode_lt (p := p) (v := v) (s0 := s0) n
  have h2 : (p.d0 ^ 8 - ch (data p v s0) 0 n) * (p.d0 + 2) ^ 7 ≤ p.d0 ^ 8 * (p.d0 + 2) ^ 7 :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h3 : p.d0 + 2 ≤ p.d0 * p.d0 := by nlinarith
  have h4 : (p.d0 + 2) ^ 7 ≤ (p.d0 * p.d0) ^ 7 := Nat.pow_le_pow_left h3 7
  have h5 : 1 ≤ p.d0 ^ 8 := Nat.one_le_pow _ _ (by omega)
  have h6 : p.d0 ^ 8 + 1 ≤ p.d0 * p.d0 ^ 8 := by
    have h7 := Nat.mul_le_mul_right (p.d0 ^ 8) hd
    omega
  unfold colour
  calc (p.d0 ^ 8 - ch (data p v s0) 0 n) * (p.d0 + 2) ^ 7 + metaCode p v s0 n
      < p.d0 ^ 8 * (p.d0 + 2) ^ 7 + (p.d0 + 2) ^ 7 := by omega
    _ = (p.d0 ^ 8 + 1) * (p.d0 + 2) ^ 7 := by ring
    _ ≤ (p.d0 * p.d0 ^ 8) * (p.d0 * p.d0) ^ 7 := Nat.mul_le_mul h6 h4
    _ = p.d0 ^ 23 := by ring
    _ ≤ p.d0 ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)

/-- Equal colours have equal metadata, for any two vertices and times. -/
theorem colour_metadata {v' : ℕ} {s0' : ℤ} {n n' : ℕ}
    (h : colour p v s0 n = colour p v' s0' n') :
    metaDigits p v s0 n = metaDigits p v' s0' n' := by
  have h1 := metaCode_lt (p := p) (v := v) (s0 := s0) n
  have h2 := metaCode_lt (p := p) (v := v') (s0 := s0') n'
  have h3 : colour p v s0 n % (p.d0 + 2) ^ 7 = metaCode p v s0 n := by
    unfold colour
    rw [Nat.mul_add_mod_of_lt h1]
  have h4 : colour p v' s0' n' % (p.d0 + 2) ^ 7 = metaCode p v' s0' n' := by
    unfold colour
    rw [Nat.mul_add_mod_of_lt h2]
  have h5 : metaCode p v s0 n = metaCode p v' s0' n' := by rw [← h3, ← h4, h]
  exact Nat.ofDigits_inj_of_len_eq (by omega) rfl (metaDigits_lt n) (metaDigits_lt n') h5

/-! ### The groups produced by the construction -/

variable (p v s0)

/-- The group assigned to `v` when both markings succeed. -/
def groupOf (n : ℕ) : GroupData :=
  let x := prim p v s0 n
  let c := coh p v s0 n
  let y : ℕ × ℤ × ℕ := (high p v s0 n).getD (0, 0, 0)
  { col := { round := (ctx x c 0).col.round, g := (ctx x c 0).col.g,
             level := (ctx x c 0).col.level, l := (selL p v s0 n).1, n := (selL p v s0 n).2,
             hround := y.1, g2 := y.2.1 }
    z := (ctx x c 0).z
    a := y.2.2
    block := (ctx x c 0).block }

variable {p v s0}

/-- The metrics only depend on the frozen context. -/
theorem dm_groupOf (n : ℕ) :
    dm p (groupOf p v s0 n) = dm p (ctx (prim p v s0 n) (coh p v s0 n) 0) := rfl

theorem ball_groupOf (n l : ℕ) (r : ℝ) (u : ℕ) (s : ℤ) :
    ball p (groupOf p v s0 n) l r u s =
      ball p (ctx (prim p v s0 n) (coh p v s0 n) 0) l r u s := by
  unfold ball
  rw [dm_groupOf]

include hv hsize in
/-- A least `l` exists: the paper's pigeonhole for the nested balls. -/
theorem selL_spec (n : ℕ) :
    1 ≤ (selL p v s0 n).1 ∧ (selL p v s0 n).1 < p.d0 ∧
      ballLog p v s0 (prim p v s0 n) (coh p v s0 n) n (selL p v s0 n).1 = (selL p v s0 n).2 ∧
      ballLog p v s0 (prim p v s0 n) (coh p v s0 n) n ((selL p v s0 n).1 + 1) =
        (selL p v s0 n).2 := by
  set x := prim p v s0 n
  set c := coh p v s0 n
  have hd : 10 ≤ p.d0 := p.d0_large
  have hex : ∃ l, 1 ≤ l ∧ l < p.d0 ∧
      ballLog p v s0 x c n l = ballLog p v s0 x c n (l + 1) := by
    refine exists_repeat (k := ballLog p v s0 x c n) (by omega) (fun l _ hl => ?_) ?_
    · refine flog32_mono (card_le_card fun w hw => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨h1, (dm_succ_le hl _ _).trans (h2.trans ?_)⟩
      have h3 : 0 ≤ 10 * ((p.d0 : ℝ) + 1) * p.b2 := by
        have h4 := b2_pos (p := p)
        positivity
      rw [R_succ]
      linarith
    · obtain ⟨h1, h2⟩ := ball_card hv hsize (ctx x c 0) p.d0 n
      have h3 := flog32_lt h1 h2
      show flog32 _ < p.d0 - 1
      omega
  have e : selL p v s0 n = (Nat.find hex, ballLog p v s0 x c n (Nat.find hex)) := by
    unfold selL leastL
    exact dif_pos hex
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  rw [e]
  exact ⟨h1, h2, rfl, h3.symm⟩

include hv hsize in
/-- **The construction of Section 6.2 yields central vertices.**  Whenever a primary and a
high round are marked, `v` is an actual use of `groupOf`; hence `mask_inclusion`,
`mask_neighbor_closure` and `mask_separation` (Lemma 6.4) apply to these groups. -/
theorem central_of_data {n : ℕ} (h1 : prim p v s0 n ≠ none) (h2 : high p v s0 n ≠ none) :
    Central p (groupOf p v s0 n) (s0 + n) v := by
  obtain ⟨⟨ρ, g, z⟩, hx⟩ := Option.ne_none_iff_exists'.mp h1
  obtain ⟨⟨ρ', g', a⟩, hy⟩ := Option.ne_none_iff_exists'.mp h2
  obtain ⟨_, x1, x2, x3⟩ := pickFirst_spec hx
  obtain ⟨_, y1, y2, y3⟩ := pickFirst_spec hy
  have hvn := pres_mono (p := p) (s0 := s0) (Nat.zero_le n) hv
  obtain ⟨l1, l2, l3, l4⟩ := selL_spec hv hsize n
  have hcoh : coh p v s0 n = cohCode z (p.size (s0 + n)) := by
    unfold coh
    simp only [hx]
  have hzle : z ≤ p.size (s0 + n) := (mem_Icc.mp x1).2
  have hsz := size_lt_two_pow hsize (s0 + n)
  have hz : (groupOf p v s0 n).z = z := by
    show ((prim p v s0 n).getD (0, 0, 0)).2.2 = z
    simp only [hx, Option.getD_some]
  have hround : (groupOf p v s0 n).col.round = ρ := by
    show ((prim p v s0 n).getD (0, 0, 0)).1 = ρ
    simp only [hx, Option.getD_some]
  have hgg : (groupOf p v s0 n).col.g = g := by
    show ((prim p v s0 n).getD (0, 0, 0)).2.1 = g
    simp only [hx, Option.getD_some]
  have ha : (groupOf p v s0 n).a = a := by
    show ((high p v s0 n).getD (0, 0, 0)).2.2 = a
    simp only [hy, Option.getD_some]
  have hhr : (groupOf p v s0 n).col.hround = ρ' := by
    show ((high p v s0 n).getD (0, 0, 0)).1 = ρ'
    simp only [hy, Option.getD_some]
  have hg2 : (groupOf p v s0 n).col.g2 = g' := by
    show ((high p v s0 n).getD (0, 0, 0)).2.1 = g'
    simp only [hy, Option.getD_some]
  have hblock : (groupOf p v s0 n).block =
      if coh p v s0 n = 0 then 0 else z / 2 ^ coh p v s0 n := by
    show (if coh p v s0 n = 0 then 0 else
      ((prim p v s0 n).getD (0, 0, 0)).2.2 / 2 ^ coh p v s0 n) = _
    simp only [hx, Option.getD_some]
  have hlevel : (groupOf p v s0 n).col.level =
      if coh p v s0 n = 0 then none else some (coh p v s0 n - 1) := rfl
  obtain ⟨b1, _⟩ := ball_card hv hsize (ctx (prim p v s0 n) (coh p v s0 n) 0) (selL p v s0 n).1 n
  obtain ⟨b2, _⟩ :=
    ball_card hv hsize (ctx (prim p v s0 n) (coh p v s0 n) 0) ((selL p v s0 n).1 + 1) n
  refine
    { v_mem := hvn
      z_mem := by rw [hz]; exact x1
      a_mem := by rw [ha]; exact y1
      z_score := by rw [hz, hround, hgg]; exact x2
      z_gap := fun w hw hwz => by
        rw [hz] at hwz
        rw [hround, hgg]
        exact x3 w hw hwz
      cohort := ?_
      l_pos := l1
      l_lt := l2
      low_ge := ?_
      high_lt := ?_
      a_score := by rw [ha, hhr, hg2, dm_groupOf]; exact y2
      a_gap := fun w hw hwa => by
        rw [ha] at hwa
        rw [hhr, hg2, dm_groupOf]
        exact y3 w hw hwa }
  · by_cases h0 : coh p v s0 n = 0
    · rw [hlevel, if_pos h0]
      show p.size (s0 + n) = (groupOf p v s0 n).z ∧ (groupOf p v s0 n).block = 0
      rw [hz, hblock, if_pos h0]
      exact ⟨cohCode_zero (by omega) hsz (hcoh.symm.trans h0), rfl⟩
    · obtain ⟨e, he⟩ : ∃ e, coh p v s0 n = e + 1 := ⟨coh p v s0 n - 1, by omega⟩
      rw [hlevel, if_neg h0, he, Nat.add_sub_cancel]
      show (groupOf p v s0 n).z / 2 ^ e = 2 * (groupOf p v s0 n).block ∧
        p.size (s0 + n) / 2 ^ e = 2 * (groupOf p v s0 n).block + 1
      rw [hz, hblock, if_neg h0, he]
      exact cohCode_succ hzle hsz (hcoh.symm.trans he)
  · have h := (flog32_spec b1).1
    have e : flog32 (ball p (ctx (prim p v s0 n) (coh p v s0 n) 0) (selL p v s0 n).1
        (p.R (selL p v s0 n).1) v (s0 + n)).card = (selL p v s0 n).2 := l3
    rw [e] at h
    rw [ball_groupOf]
    exact h
  · have h := (flog32_spec b2).2
    have e : flog32 (ball p (ctx (prim p v s0 n) (coh p v s0 n) 0) ((selL p v s0 n).1 + 1)
        (p.R ((selL p v s0 n).1 + 1)) v (s0 + n)).card = (selL p v s0 n).2 := l4
    rw [e] at h
    rw [ball_groupOf]
    exact h

end Data

end

end OpenAI086.Manuscript.Mask

#print axioms OpenAI086.Manuscript.Mask.data_changes
#print axioms OpenAI086.Manuscript.Mask.colour_antitone
#print axioms OpenAI086.Manuscript.Mask.colour_lt
#print axioms OpenAI086.Manuscript.Mask.colour_metadata
#print axioms OpenAI086.Manuscript.Mask.central_of_data
