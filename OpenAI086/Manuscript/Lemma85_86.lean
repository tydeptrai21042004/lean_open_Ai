import Mathlib

/-!
# Lemmas 8.5 and 8.6 of the manuscript, exactly as printed (pp. 69-70)

This file depends on Mathlib only.

* `entry_rank_summation` is Lemma 8.5 (first inequality), with a real cap `M`.
* `harmonic_le_one_add_log` is Lemma 8.5 (second inequality).
* `bad_density_chains` is Lemma 8.6 *as printed*.  The manuscript assumes
  `P i h ⊆ C i h ⊆ P (i+1) h` only for `i < N`; nothing relates `P N h` and
  `C N h` at the last position.  Its proof sums `c_{i,h} - p_{i,h}` over all `i`,
  including the last one, which needs `P N h ⊆ C N h`.  That inclusion is not
  needed for the conclusion: the last position is charged the trivial bound one
  per height, and this unit is recovered because the integer part of the base-1.1
  logarithm of a cardinality skips the values `1, ..., 6`.

Positions are indexed `0, ..., N-1` instead of `1, ..., N`.
-/

namespace OpenAI086.Manuscript

open Finset

/-- `H_n = ∑_{r=1}^n 1/r`. -/
noncomputable def harm (n : ℕ) : ℝ := ∑ r ∈ range n, 1 / ((r : ℝ) + 1)

theorem harm_nonneg (n : ℕ) : 0 ≤ harm n :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem harm_succ (n : ℕ) : harm (n + 1) = harm n + 1 / ((n : ℝ) + 1) := by
  simp [harm, Finset.sum_range_succ]

theorem harm_mono {a b : ℕ} (h : a ≤ b) : harm a ≤ harm b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [harm_succ]
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- The block `a+1, ..., b` contributes at least `(b-a)/b` to `H_b`. -/
theorem harm_block {a b : ℕ} (hab : a ≤ b) :
    ((b : ℝ) - a) * (1 / (b : ℝ)) ≤ harm b - harm a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [harm_succ]
    push_cast
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have han : (a : ℝ) ≤ n := by exact_mod_cast hn
    have key : ((n : ℝ) - a) * (1 / ((n : ℝ) + 1)) ≤ ((n : ℝ) - a) * (1 / (n : ℝ)) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        have : a = 0 := by omega
        subst this
        simp
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact one_div_le_one_div_of_le hn0 (by linarith)
    have : ((n : ℝ) + 1 - a) * (1 / ((n : ℝ) + 1)) =
        ((n : ℝ) - a) * (1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) := by ring
    rw [this]
    linarith

/-- Second assertion of Lemma 8.5, for a natural cap. -/
theorem harm_le_log (n : ℕ) (hn : 1 ≤ n) : harm n ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [harm]
  | succ n hn ih =>
    rw [harm_succ]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 hn1)
    rw [Real.log_div hn0.ne' hn1.ne'] at h
    have he : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [he] at h
    push_cast
    linarith

/-- Second assertion of Lemma 8.5 with a real cap `M ≥ 1`. -/
theorem harmonic_le_one_add_log (M : ℝ) (hM : 1 ≤ M) :
    harm ⌊M⌋₊ ≤ 1 + Real.log M := by
  have h1 : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by simpa using hM)
  have h0 : (0 : ℝ) < (⌊M⌋₊ : ℝ) := by exact_mod_cast h1
  have hle : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le (by linarith)
  have := harm_le_log _ h1
  have := Real.log_le_log h0 hle
  linarith

section EntryRank

variable {α : Type*} [DecidableEq α]

/-- First-entry weights: a label that enters an increasing chain at time `t`
receives weight `1/|S t|`; the total weight is at most a harmonic number. -/
theorem entry_weight (S : ℕ → Finset α) (n : ℕ)
    (hm : ∀ t < n, S t ⊆ S (t + 1)) (hne : ∀ t ≤ n, (S t).Nonempty) :
    ∃ w : α → ℝ, (∀ a, 0 ≤ w a) ∧
      (∀ t ≤ n, ∀ a ∈ S t, 1 / ((S t).card : ℝ) ≤ w a) ∧
      ∑ a ∈ S n, w a ≤ harm (S n).card := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1 / ((S 0).card : ℝ), fun _ => by positivity, ?_, ?_⟩
    · intro t ht a _
      have : t = 0 := by omega
      subst this
      exact le_rfl
    · have h := harm_block (Nat.zero_le (S 0).card)
      have h0 : harm 0 = 0 := by simp [harm]
      show ∑ _a ∈ S 0, 1 / ((S 0).card : ℝ) ≤ harm (S 0).card
      rw [sum_const, nsmul_eq_mul]
      rw [h0, Nat.cast_zero, sub_zero, sub_zero] at h
      exact h
  | succ n ih =>
    obtain ⟨w, hw0, hw1, hw2⟩ := ih (fun t ht => hm t (by omega)) (fun t ht => hne t (by omega))
    have hsub := hm n (by omega)
    have hcard : (S n).card ≤ (S (n + 1)).card := card_le_card hsub
    have hpos : (0 : ℝ) < (S n).card := by exact_mod_cast card_pos.mpr (hne n (by omega))
    refine ⟨fun a => if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ), ?_, ?_, ?_⟩
    · intro a
      dsimp only
      split_ifs
      · exact hw0 a
      · positivity
    · intro t ht a ha
      dsimp only
      rcases Nat.lt_or_ge n t with h | h
      · have : t = n + 1 := by omega
        subst this
        split_ifs with hh
        · refine le_trans ?_ (hw1 n le_rfl a hh)
          exact one_div_le_one_div_of_le hpos (by exact_mod_cast hcard)
        · exact le_rfl
      · have hmono : ∀ k, t ≤ k → k ≤ n → S t ⊆ S k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => intro _; exact Subset.rfl
          | succ k _ ihk => intro hkn; exact (ihk (by omega)).trans (hm k (by omega))
        rw [if_pos (hmono n h le_rfl ha)]
        exact hw1 t h a ha
    · show ∑ a ∈ S (n + 1), (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ)) ≤
        harm (S (n + 1)).card
      have hsplit : ∑ a ∈ S (n + 1) \ S n,
            (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ)) +
          ∑ a ∈ S n, (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ)) =
          ∑ a ∈ S (n + 1), (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ)) :=
        sum_sdiff hsub
      rw [← hsplit]
      have h1 : ∑ a ∈ S (n + 1) \ S n, (if a ∈ S n then w a else
          1 / ((S (n + 1)).card : ℝ)) =
          (((S (n + 1)).card : ℝ) - (S n).card) * (1 / ((S (n + 1)).card : ℝ)) := by
        calc ∑ a ∈ S (n + 1) \ S n, (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ))
            = ∑ _a ∈ S (n + 1) \ S n, 1 / ((S (n + 1)).card : ℝ) :=
              sum_congr rfl fun a ha => if_neg (mem_sdiff.mp ha).2
          _ = _ := by
              rw [sum_const, card_sdiff_of_subset hsub, nsmul_eq_mul, Nat.cast_sub hcard]
      have h2 : ∑ a ∈ S n, (if a ∈ S n then w a else 1 / ((S (n + 1)).card : ℝ)) =
          ∑ a ∈ S n, w a := sum_congr rfl fun a ha => if_pos ha
      rw [h1, h2]
      have := harm_block hcard
      linarith

/-- **Lemma 8.5** (entry-rank summation), first assertion.  `T` nonempty sets,
increasing in time, of cardinality at most the real number `M`; `X t ⊆ S t`, and
every label belongs to at most `A` of the sets `X t`. -/
theorem entry_rank_summation (S X : ℕ → Finset α) (T : ℕ) (M A : ℝ) (hA : 0 ≤ A)
    (hm : ∀ t, t + 1 < T → S t ⊆ S (t + 1)) (hne : ∀ t < T, (S t).Nonempty)
    (hc : ∀ t < T, ((S t).card : ℝ) ≤ M) (hX : ∀ t < T, X t ⊆ S t)
    (hinc : ∀ a, (((range T).filter fun t => a ∈ X t).card : ℝ) ≤ A) :
    ∑ t ∈ range T, ((X t).card : ℝ) / (S t).card ≤ A * harm ⌊M⌋₊ := by
  rcases T with _ | n
  · simpa using mul_nonneg hA (harm_nonneg _)
  obtain ⟨w, hw0, hw1, hw2⟩ := entry_weight S n (fun t ht => hm t (by omega))
    (fun t ht => hne t (by omega))
  have hmono : ∀ t ≤ n, S t ⊆ S n := by
    intro t ht
    have : ∀ k, t ≤ k → k ≤ n → S t ⊆ S k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; exact Subset.rfl
      | succ k _ ihk => intro hkn; exact (ihk (by omega)).trans (hm k (by omega))
    exact this n ht le_rfl
  have h1 : ∀ t ∈ range (n + 1), ((X t).card : ℝ) / (S t).card ≤
      ∑ a ∈ S n, if a ∈ X t then w a else 0 := by
    intro t ht
    have ht' : t < n + 1 := mem_range.mp ht
    have hsub : X t ⊆ S n := (hX t ht').trans (hmono t (by omega))
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    calc ((X t).card : ℝ) / (S t).card = ∑ _a ∈ X t, 1 / ((S t).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ X t, w a := sum_le_sum fun a ha => hw1 t (by omega) a (hX t ht' ha)
  calc ∑ t ∈ range (n + 1), ((X t).card : ℝ) / (S t).card
      ≤ ∑ t ∈ range (n + 1), ∑ a ∈ S n, (if a ∈ X t then w a else 0) := sum_le_sum h1
    _ = ∑ a ∈ S n, (((range (n + 1)).filter fun t => a ∈ X t).card : ℝ) * w a := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ S n, A * w a :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hinc a) (hw0 a)
    _ = A * ∑ a ∈ S n, w a := by rw [mul_sum]
    _ ≤ A * harm ⌊M⌋₊ := by
        refine mul_le_mul_of_nonneg_left (hw2.trans (harm_mono ?_)) hA
        exact Nat.le_floor (hc n (by omega))

end EntryRank

/-! ### The floor logarithm -/

/-- `⌊log_{1.1} n⌋`. -/
noncomputable def flog (n : ℕ) : ℤ := ⌊Real.logb (11 / 10) (n : ℝ)⌋

theorem flog_one : flog 1 = 0 := by simp [flog]

theorem flog_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : flog a ≤ flog b := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  exact Int.floor_mono
    (Real.logb_le_logb_of_le (by norm_num) ha' (by exact_mod_cast hab))

/-- The first value after zero is far larger than one; two suffices here. -/
theorem two_le_flog {a : ℕ} (ha : 2 ≤ a) : 2 ≤ flog a := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  refine Int.le_floor.mpr ?_
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  have : ((11 : ℝ) / 10) ^ (((2 : ℤ) : ℝ)) = 121 / 100 := by
    rw [Real.rpow_intCast]
    norm_num
  rw [this]
  linarith

theorem flog_le_cap {a : ℕ} {M : ℝ} (ha : 1 ≤ a) (hM : (a : ℝ) ≤ M) :
    flog a ≤ ⌊Real.logb (11 / 10) M⌋ := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  exact Int.floor_mono (Real.logb_le_logb_of_le (by norm_num) ha' hM)

/-- The compressed rank, which removes the unused value one. -/
noncomputable def rk (n : ℕ) : ℝ := ((max (flog n - 1) 0 : ℤ) : ℝ)

theorem rk_nonneg (n : ℕ) : 0 ≤ rk n := by
  have h : (0 : ℤ) ≤ max (flog n - 1) 0 := le_max_right _ _
  unfold rk
  exact_mod_cast h

theorem rk_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : rk a ≤ rk b := by
  have h0 := flog_mono ha hab
  have h : max (flog a - 1) 0 ≤ max (flog b - 1) 0 := max_le_max (by omega) le_rfl
  unfold rk
  exact_mod_cast h

theorem rk_gap {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hne : flog a ≠ flog b) :
    rk a + 1 ≤ rk b := by
  have hmono := flog_mono ha hab
  have hlt : flog a < flog b := lt_of_le_of_ne hmono hne
  have hb : 2 ≤ b := by
    by_contra h
    have h1 : a = b := by omega
    exact hne (by rw [h1])
  have hb2 := two_le_flog hb
  have h3 : max (flog a - 1) 0 + 1 ≤ max (flog b - 1) 0 := by
    rcases Nat.lt_or_ge a 2 with h | h
    · have h1 : a = 1 := by omega
      subst h1
      rw [flog_one]
      omega
    · have := two_le_flog h
      omega
  unfold rk
  exact_mod_cast h3

theorem rk_le_cap {a : ℕ} {M : ℝ} (ha : 1 ≤ a) (haM : (a : ℝ) ≤ M) (hM : 2 ≤ M) :
    rk a ≤ (⌊Real.logb (11 / 10) M⌋ : ℝ) - 1 := by
  have h1 := flog_le_cap ha haM
  have h2 : (2 : ℤ) ≤ ⌊Real.logb (11 / 10) M⌋ :=
    (two_le_flog le_rfl).trans (flog_le_cap (a := 2) (by norm_num) (by simpa using hM))
  have h3 : max (flog a - 1) 0 ≤ ⌊Real.logb (11 / 10) M⌋ - 1 := by omega
  unfold rk
  exact_mod_cast h3

/-! ### Two telescoping bounds -/

theorem lag_telescope (p : ℕ → ℝ) (D H : ℕ) (K : ℝ)
    (h0 : ∀ h < D, 0 ≤ p h) (h1 : ∀ h < D, p (H + h) ≤ K) :
    ∑ h ∈ range H, (p (h + D) - p h) ≤ D * K := by
  have e1 := sum_range_add p H D
  have e2 := sum_range_add p D H
  rw [Nat.add_comm D H] at e2
  have e3 : ∑ h ∈ range H, p (h + D) = ∑ h ∈ range H, p (D + h) :=
    sum_congr rfl fun h _ => by rw [Nat.add_comm]
  have b0 : 0 ≤ ∑ h ∈ range D, p h := sum_nonneg fun h hh => h0 h (mem_range.mp hh)
  have b1 : ∑ h ∈ range D, p (H + h) ≤ D * K := by
    have := sum_le_card_nsmul (range D) (fun h => p (H + h)) K
      (fun h hh => h1 h (mem_range.mp hh))
    simpa using this
  rw [sum_sub_distrib, e3]
  linarith

theorem position_telescope (p c : ℕ → ℝ) (n : ℕ) (K : ℝ)
    (h0 : 0 ≤ p 0) (hK : p n ≤ K) (hcp : ∀ i < n, c i ≤ p (i + 1)) :
    ∑ i ∈ range n, (c i - p i) ≤ K := by
  have h : ∑ i ∈ range n, (c i - p i) ≤ ∑ i ∈ range n, (p (i + 1) - p i) :=
    sum_le_sum fun i hi => by linarith [hcp i (mem_range.mp hi)]
  rw [sum_range_sub] at h
  linarith

/-! ### Lemma 8.6 -/

section BadDensity

variable {α : Type*} [DecidableEq α]

/-- The badness predicate of Lemma 8.6 at position `i` and height `h`. -/
def BadHeight (P C Y : ℕ → ℕ → Finset α) (X : ℕ → Finset α) (D : ℕ) (β : ℝ)
    (i h : ℕ) : Prop :=
  h < D ∨ flog (P i (h - D)).card ≠ flog (C i h).card ∨
    β < (((X i ∪ Y i h) ∩ C i h).card : ℝ) / (C i h).card

/-- Pointwise control of one bad incidence by the two budgets. -/
theorem bad_pointwise {Po Pn C X Y : Finset α} {β : ℝ} (hβ : 0 < β)
    (hne : Po.Nonempty) (h1 : Po ⊆ Pn) (h2 : Pn ⊆ C)
    (hbad : flog Po.card ≠ flog C.card ∨ β < (((X ∪ Y) ∩ C).card : ℝ) / C.card) :
    1 ≤ (rk Pn.card - rk Po.card) + β⁻¹ * ((((Y \ X) ∩ C).card : ℝ) / C.card) +
      ((rk C.card - rk Pn.card) + β⁻¹ * (((X ∩ C).card : ℝ) / C.card)) := by
  have hpo : 1 ≤ Po.card := card_pos.mpr hne
  have hon := card_le_card h1
  have hnc := card_le_card h2
  have m1 := rk_mono hpo hon
  have m2 := rk_mono (hpo.trans hon) hnc
  have hy : 0 ≤ β⁻¹ * ((((Y \ X) ∩ C).card : ℝ) / C.card) := by positivity
  have hx : 0 ≤ β⁻¹ * (((X ∩ C).card : ℝ) / C.card) := by positivity
  rcases hbad with h | h
  · have := rk_gap hpo (hon.trans hnc) h
    linarith
  · have hu : (((X ∪ Y) ∩ C).card : ℝ) ≤ ((X ∩ C).card : ℝ) + (((Y \ X) ∩ C).card : ℝ) := by
      have hs : (X ∪ Y) ∩ C ⊆ (X ∩ C) ∪ ((Y \ X) ∩ C) := by
        intro a ha
        simp only [mem_inter, mem_union, mem_sdiff] at ha ⊢
        tauto
      exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
    have hd := div_le_div_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) C.card)
    rw [add_div] at hd
    have h3 : β⁻¹ * β ≤ β⁻¹ * (((X ∩ C).card : ℝ) / C.card +
        (((Y \ X) ∩ C).card : ℝ) / C.card) :=
      mul_le_mul_of_nonneg_left (h.le.trans hd) (inv_nonneg.mpr hβ.le)
    rw [inv_mul_cancel₀ hβ.ne', mul_add] at h3
    linarith

/-- **Lemma 8.6** (bad-density chains), exactly as printed in the manuscript. -/
theorem bad_density_chains (N J D : ℕ) (M δ β A B : ℝ)
    (P C Y : ℕ → ℕ → Finset α) (X : ℕ → Finset α)
    (hN : 1 ≤ N) (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hD : 1 ≤ D) (hDJ : D ≤ J) (hM : 1 ≤ M) (hA : 0 ≤ A)
    -- nonempty sets of cardinality at most `M`
    (hPne : ∀ i < N, ∀ h ≤ J, (P i h).Nonempty) (hCne : ∀ i < N, ∀ h ≤ J, (C i h).Nonempty)
    (hPM : ∀ i < N, ∀ h ≤ J, ((P i h).card : ℝ) ≤ M)
    (hCM : ∀ i < N, ∀ h ≤ J, ((C i h).card : ℝ) ≤ M)
    -- each increasing in `h`
    (hPh : ∀ i < N, ∀ h k, h ≤ k → k ≤ J → P i h ⊆ P i k)
    (hCh : ∀ i < N, ∀ h k, h ≤ k → k ≤ J → C i h ⊆ C i k)
    -- `P i h ⊆ C i h ⊆ P (i+1) h`, *not* required at the last position
    (hPC : ∀ i, i + 1 < N → ∀ h ≤ J, P i h ⊆ C i h)
    (hCP : ∀ i, i + 1 < N → ∀ h ≤ J, C i h ⊆ P (i + 1) h)
    -- each primary is exceptional at at most `B` positions
    (hX : ∀ a, (((range N).filter fun i => a ∈ X i).card : ℝ) ≤ B)
    -- a nonexceptional primary is height-bad at at most `A` heights
    (hY : ∀ i < N, ∀ a, a ∉ X i →
      (((range (J + 1)).filter fun h => a ∈ Y i h).card : ℝ) ≤ A)
    -- each position has more than `δ (J+1)` bad heights
    (hbad : ∀ i < N, δ * ((J : ℝ) + 1) <
      ({h ∈ Set.Iic J | BadHeight P C Y X D β i h}.ncard : ℝ))
    (hJ : 2 * ((D : ℝ) * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + 1) + β⁻¹ * A * harm ⌊M⌋₊) / δ
      ≤ (J : ℝ) + 1) :
    (N : ℝ) < 2 / δ * ((⌊Real.logb (11 / 10) M⌋ : ℝ) + β⁻¹ * B * harm ⌊M⌋₊) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨H, hH⟩ : ∃ H, J + 1 = H + D := ⟨J + 1 - D, by omega⟩
  have hHJ : ((H : ℝ) + D) = (J : ℝ) + 1 := by exact_mod_cast hH.symm
  set L : ℝ := (⌊Real.logb (11 / 10) M⌋ : ℝ) with hL
  set HM : ℝ := harm ⌊M⌋₊ with hHM
  have hHM0 : 0 ≤ HM := harm_nonneg _
  have hJ' : 2 * ((D : ℝ) * (L + 1) + β⁻¹ * A * HM) ≤ δ * ((J : ℝ) + 1) := by
    have := (div_le_iff₀ hδ).mp hJ
    linarith
  have hJpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hβi : 1 ≤ β⁻¹ := (one_le_inv₀ hβ).mpr hβ1.le
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact_mod_cast Int.floor_nonneg.mpr (Real.logb_nonneg (by norm_num) hM)
  -- the number of bad heights as a finite filter
  have hcount : ∀ i, ({h ∈ Set.Iic J | BadHeight P C Y X D β i h}.ncard : ℝ) =
      (((range (J + 1)).filter fun h => BadHeight P C Y X D β i h).card : ℝ) := by
    intro i
    rw [← Set.ncard_coe_finset]
    congr 2
    ext h
    simp [Nat.lt_succ_iff]
  -- separate the first `D` heights
  let bd : ℕ → ℕ → ℝ := fun i h => if BadHeight P C Y X D β i (h + D) then 1 else 0
  have hsplit : ∀ i, (((range (J + 1)).filter fun h => BadHeight P C Y X D β i h).card : ℝ) ≤
      D + ∑ h ∈ range H, bd i h := by
    intro i
    rw [card_filter]
    push_cast
    rw [hH, Nat.add_comm H D, sum_range_add]
    have := sum_le_card_nsmul (range D)
      (fun h => if BadHeight P C Y X D β i h then (1 : ℝ) else 0) 1
      (fun h _ => by dsimp only; split_ifs <;> norm_num)
    refine add_le_add ?_ (le_of_eq (sum_congr rfl fun h _ => ?_))
    · simpa using this
    · show (if BadHeight P C Y X D β i (D + h) then (1 : ℝ) else 0) =
        if BadHeight P C Y X D β i (h + D) then (1 : ℝ) else 0
      rw [Nat.add_comm D h]
  have hlow : ∀ i < n + 1, δ * ((J : ℝ) + 1) < D + ∑ h ∈ range H, bd i h := fun i hi =>
    ((hbad i hi).trans_eq (hcount i)).trans_le (hsplit i)
  rcases lt_or_ge M 2 with hM2 | hM2
  · ---------------- all sets are singletons ----------------
    have hfl : ⌊M⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      constructor <;> norm_num <;> linarith
    have hHM1 : HM = 1 := by simp [hHM, hfl, harm]
    have hone : ∀ S : Finset α, S.Nonempty → (S.card : ℝ) ≤ M → S.card = 1 := by
      intro S hS hSM
      have h1 : 1 ≤ S.card := card_pos.mpr hS
      have h2 : (S.card : ℝ) < 2 := hSM.trans_lt hM2
      have h3 : S.card < 2 := by exact_mod_cast h2
      omega
    -- one label for each position
    have hlab : ∀ i < n + 1, ∃ a, a ∈ X i ∧ ∀ h ≤ J, C i h = {a} := by
      intro i hi
      obtain ⟨a, ha⟩ := card_eq_one.mp (hone _ (hCne i hi J le_rfl) (hCM i hi J le_rfl))
      have hall : ∀ h ≤ J, C i h = {a} := by
        intro h hh
        have hs := hCh i hi h J hh le_rfl
        rw [ha] at hs
        exact (subset_singleton_iff.mp hs).resolve_left (hCne i hi h hh).ne_empty
      refine ⟨a, ?_, hall⟩
      by_contra haX
      have hle : ∑ h ∈ range H, bd i h ≤ A := by
        have h1 : ∑ h ∈ range H, bd i h ≤ ∑ h ∈ range H, if a ∈ Y i (D + h) then (1 : ℝ) else 0 := by
          refine sum_le_sum fun h hh => ?_
          have hh' : h < H := mem_range.mp hh
          dsimp only [bd]
          by_cases hb : BadHeight P C Y X D β i (h + D)
          · rw [if_pos hb]
            have hc := hall (h + D) (by omega)
            rcases hb with hb | hb | hb
            · omega
            · exfalso
              apply hb
              rw [hone _ (hPne i hi (h + D - D) (by omega)) (hPM i hi (h + D - D) (by omega)), hc,
                card_singleton]
            · rw [hc] at hb
              have : a ∈ Y i (h + D) := by
                by_contra hay
                have he : (X i ∪ Y i (h + D)) ∩ {a} = ∅ := by
                  rw [inter_singleton_of_notMem]
                  simp [haX, hay]
                rw [he] at hb
                simp at hb
                linarith
              rw [Nat.add_comm D h, if_pos this]
          · rw [if_neg hb]
            split_ifs <;> norm_num
        have h2 := hY i hi a haX
        rw [card_filter] at h2
        push_cast at h2
        rw [hH, Nat.add_comm H D, sum_range_add] at h2
        have h3 : 0 ≤ ∑ h ∈ range D, if a ∈ Y i h then (1 : ℝ) else 0 :=
          sum_nonneg fun h _ => by split_ifs <;> norm_num
        linarith
      have h4 := hlow i hi
      rw [hHM1] at hJ'
      have h5 : A ≤ β⁻¹ * A := le_mul_of_one_le_left hA hβi
      have h6 : (0 : ℝ) ≤ D * L := by positivity
      nlinarith
    haveI : Nonempty α := ⟨(hPne 0 (by omega) 0 (by omega)).choose⟩
    choose! lab hlabX hlabC using hlab
    have hstep : ∀ i < n, lab i = lab 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have h1 := (hCP i (by omega) 0 (by omega)).trans (hPC (i + 1) (by omega) 0 (by omega))
        rw [hlabC i (by omega) 0 (by omega), hlabC (i + 1) (by omega) 0 (by omega)] at h1
        have h2 : lab i = lab (i + 1) := by simpa using h1
        rw [← h2, ih (by omega)]
    have hB1 : 1 ≤ B := by
      refine le_trans ?_ (hX (lab 0))
      have : 0 < ((range (n + 1)).filter fun i => lab 0 ∈ X i).card :=
        card_pos.mpr ⟨0, by simp [hlabX 0 (by omega)]⟩
      exact_mod_cast this
    have hBn : (n : ℝ) ≤ B := by
      refine le_trans ?_ (hX (lab 0))
      have : range n ⊆ (range (n + 1)).filter fun i => lab 0 ∈ X i := by
        intro i hi
        have hi' := mem_range.mp hi
        rw [mem_filter, mem_range]
        exact ⟨by omega, by rw [← hstep i hi']; exact hlabX i (by omega)⟩
      have := card_le_card this
      rw [card_range] at this
      exact_mod_cast this
    rw [hHM1]
    push_cast
    have hδi : 1 < δ⁻¹ := (one_lt_inv₀ hδ).mpr hδ1
    have e : 2 / δ * (L + β⁻¹ * B * 1) = 2 * (δ⁻¹ * L) + 2 * (δ⁻¹ * (β⁻¹ * B)) := by
      rw [div_eq_mul_inv]; ring
    rw [e]
    have k1 : B ≤ β⁻¹ * B := le_mul_of_one_le_left (by linarith) hβi
    have k2 : β⁻¹ * B < δ⁻¹ * (β⁻¹ * B) := lt_mul_of_one_lt_left (by linarith) hδi
    have k3 : 0 ≤ δ⁻¹ * L := mul_nonneg (by positivity) hL0
    linarith
  · ---------------- the general case ----------------
    let p : ℕ → ℕ → ℝ := fun i h => rk (P i h).card
    let c : ℕ → ℕ → ℝ := fun i h => rk (C i h).card
    let y : ℕ → ℕ → ℝ := fun i h => (((Y i h \ X i) ∩ C i h).card : ℝ) / (C i h).card
    let x : ℕ → ℕ → ℝ := fun i h => ((X i ∩ C i h).card : ℝ) / (C i h).card
    have hPcap : ∀ i < n + 1, ∀ h ≤ J, p i h ≤ L - 1 := fun i hi h hh =>
      rk_le_cap (card_pos.mpr (hPne i hi h hh)) (hPM i hi h hh) hM2
    -- pointwise bound away from the last position
    have hpt : ∀ i < n, ∀ h < H, bd i h ≤
        ((p i (h + D) - p i h) + β⁻¹ * y i (h + D)) +
        ((c i (h + D) - p i (h + D)) + β⁻¹ * x i (h + D)) := by
      intro i hi h hh
      have hPP := hPh i (by omega) h (h + D) (by omega) (by omega)
      have hPC' := hPC i (by omega) (h + D) (by omega)
      have hne := hPne i (by omega) h (by omega)
      dsimp only [bd, p, c, x, y]
      by_cases hb : BadHeight P C Y X D β i (h + D)
      · rw [if_pos hb]
        rcases hb with hb | hb
        · omega
        · rw [Nat.add_sub_cancel] at hb
          exact bad_pointwise hβ hne hPP hPC' hb
      · rw [if_neg hb]
        have m1 := rk_mono (card_pos.mpr hne) (card_le_card hPP)
        have m2 := rk_mono (card_pos.mpr (hne.mono hPP)) (card_le_card hPC')
        have hy : 0 ≤ β⁻¹ * ((((Y i (h + D) \ X i) ∩ C i (h + D)).card : ℝ) /
          (C i (h + D)).card) := by positivity
        have hx : 0 ≤ β⁻¹ * (((X i ∩ C i (h + D)).card : ℝ) / (C i (h + D)).card) := by
          positivity
        linarith
    -- the budget of one position
    have hrow : ∀ i < n, ∑ h ∈ range H, ((p i (h + D) - p i h) + β⁻¹ * y i (h + D)) ≤
        D * (L - 1) + β⁻¹ * (A * HM) := by
      intro i hi
      rw [sum_add_distrib, ← mul_sum]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · exact lag_telescope (p i) D H (L - 1) (fun h _ => rk_nonneg _)
          (fun h hh => hPcap i (by omega) (H + h) (by omega))
      · refine entry_rank_summation (fun h => C i (h + D))
          (fun h => (Y i (h + D) \ X i) ∩ C i (h + D)) H M A hA ?_ ?_ ?_ ?_ ?_
        · intro t ht
          exact hCh i (by omega) (t + D) (t + 1 + D) (by omega) (by omega)
        · intro t ht
          exact hCne i (by omega) (t + D) (by omega)
        · intro t ht
          exact hCM i (by omega) (t + D) (by omega)
        · intro t _
          exact inter_subset_right
        · intro a
          show (((range H).filter fun h => a ∈ (Y i (h + D) \ X i) ∩ C i (h + D)).card : ℝ) ≤ A
          by_cases ha : a ∈ X i
          · have : ((range H).filter fun h => a ∈ (Y i (h + D) \ X i) ∩ C i (h + D)) = ∅ := by
              apply filter_false_of_mem
              intro h _ hmem
              exact (mem_sdiff.mp (mem_inter.mp hmem).1).2 ha
            rw [this]
            simpa using hA
          · refine le_trans ?_ (hY i (by omega) a ha)
            have : ((range H).filter fun h => a ∈ (Y i (h + D) \ X i) ∩ C i (h + D)).card ≤
                ((range (J + 1)).filter fun h => a ∈ Y i h).card := by
              refine card_le_card_of_injOn (fun h => h + D) ?_ ?_
              · intro h hh
                simp only [coe_filter, mem_range, mem_inter, mem_sdiff, Set.mem_setOf_eq] at hh ⊢
                have hh1 := hh.1
                exact ⟨by omega, hh.2.1.1⟩
              · intro u _ v _ huv
                simpa using huv
            exact_mod_cast this
    -- the budget of one height, over all positions but the last
    have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) (hX (hPne 0 (by omega) 0 (by omega)).choose)
    have hcol : ∀ h < H, ∑ i ∈ range n, ((c i (h + D) - p i (h + D)) + β⁻¹ * x i (h + D)) ≤
        (L - 1) + β⁻¹ * (B * HM) := by
      intro h hh
      rw [sum_add_distrib, ← mul_sum]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · refine position_telescope (fun i => p i (h + D)) (fun i => c i (h + D)) n (L - 1)
          (rk_nonneg _) (hPcap n (by omega) (h + D) (by omega)) ?_
        intro i hi
        exact rk_mono (card_pos.mpr (hCne i (by omega) (h + D) (by omega)))
          (card_le_card (hCP i (by omega) (h + D) (by omega)))
      · refine entry_rank_summation (fun i => C i (h + D))
          (fun i => X i ∩ C i (h + D)) n M B hB0 ?_ ?_ ?_ ?_ ?_
        · intro t ht
          exact (hCP t (by omega) (h + D) (by omega)).trans
            (hPC (t + 1) (by omega) (h + D) (by omega))
        · intro t ht
          exact hCne t (by omega) (h + D) (by omega)
        · intro t ht
          exact hCM t (by omega) (h + D) (by omega)
        · intro t _
          exact inter_subset_right
        · intro a
          show (((range n).filter fun i => a ∈ X i ∩ C i (h + D)).card : ℝ) ≤ B
          refine le_trans ?_ (hX a)
          have : ((range n).filter fun i => a ∈ X i ∩ C i (h + D)) ⊆
              (range (n + 1)).filter fun i => a ∈ X i := by
            intro i hi
            rw [mem_filter, mem_range] at hi ⊢
            have hi1 := hi.1
            exact ⟨by omega, (mem_inter.mp hi.2).1⟩
          exact_mod_cast card_le_card this
    -- total count over all positions but the last
    have htotal : ∑ i ∈ range n, ∑ h ∈ range H, bd i h ≤
        n * (D * (L - 1) + β⁻¹ * (A * HM)) + H * ((L - 1) + β⁻¹ * (B * HM)) := by
      calc ∑ i ∈ range n, ∑ h ∈ range H, bd i h
          ≤ ∑ i ∈ range n, ∑ h ∈ range H, (((p i (h + D) - p i h) + β⁻¹ * y i (h + D)) +
              ((c i (h + D) - p i (h + D)) + β⁻¹ * x i (h + D))) :=
            sum_le_sum fun i hi => sum_le_sum fun h hh =>
              hpt i (mem_range.mp hi) h (mem_range.mp hh)
        _ = ∑ i ∈ range n, ∑ h ∈ range H, ((p i (h + D) - p i h) + β⁻¹ * y i (h + D)) +
            ∑ h ∈ range H, ∑ i ∈ range n,
              ((c i (h + D) - p i (h + D)) + β⁻¹ * x i (h + D)) := by
            rw [sum_comm (s := range H), ← sum_add_distrib]
            exact sum_congr rfl fun i _ => sum_add_distrib
        _ ≤ _ := by
            refine add_le_add ?_ ?_
            · have := sum_le_card_nsmul (range n) _ _ (fun i hi => hrow i (mem_range.mp hi))
              simpa using this
            · have := sum_le_card_nsmul (range H) _ _ (fun h hh => hcol h (mem_range.mp hh))
              simpa using this
    -- the last position is charged one per height
    have hlast : ∑ h ∈ range H, bd n h ≤ H := by
      have := sum_le_card_nsmul (range H) (bd n) 1
        (fun h _ => by dsimp only [bd]; split_ifs <;> norm_num)
      simpa using this
    -- lower bound for the first `n` positions
    have hlowsum : (n : ℝ) * (δ * ((J : ℝ) + 1)) ≤ ∑ i ∈ range n, ((D : ℝ) + ∑ h ∈ range H, bd i h) := by
      have := card_nsmul_le_sum (range n) (fun i => (D : ℝ) + ∑ h ∈ range H, bd i h)
        (δ * ((J : ℝ) + 1)) (fun i hi => (hlow i (by have := mem_range.mp hi; omega)).le)
      simpa using this
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hlowsum
    have hlown := hlow n (by omega)
    set Q : ℝ := (D : ℝ) * (L + 1) + β⁻¹ * A * HM with hQ
    set R : ℝ := L + β⁻¹ * B * HM with hR
    have hR1 : 0 ≤ (L - 1) + β⁻¹ * (B * HM) := by
      have h1 := (rk_nonneg _).trans (hPcap 0 (by omega) 0 (by omega))
      have h2 : 0 ≤ β⁻¹ * (B * HM) := by positivity
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hDn : (0 : ℝ) ≤ n * D := by positivity
    have hHle : (H : ℝ) ≤ (J : ℝ) + 1 := by linarith
    have hup1 : (n : ℝ) * D + (n * (D * (L - 1) + β⁻¹ * (A * HM))) ≤ n * Q := by
      have : (n : ℝ) * Q - (n * D + (n * (D * (L - 1) + β⁻¹ * (A * HM)))) = n * D := by
        rw [hQ]; ring
      linarith
    have hup2 : (H : ℝ) * ((L - 1) + β⁻¹ * (B * HM)) ≤
        ((J : ℝ) + 1) * ((L - 1) + β⁻¹ * (B * HM)) := mul_le_mul_of_nonneg_right hHle hR1
    have hup3 : ((J : ℝ) + 1) * ((L - 1) + β⁻¹ * (B * HM)) + ((J : ℝ) + 1) =
        ((J : ℝ) + 1) * R := by rw [hR]; ring
    have hQ2 : (n : ℝ) * (2 * Q) ≤ n * (δ * ((J : ℝ) + 1)) := mul_le_mul_of_nonneg_left hJ' hn0
    have hfinal : ((n : ℝ) + 1) * (δ * ((J : ℝ) + 1)) < 2 * (((J : ℝ) + 1) * R) := by
      have hpos : 0 < δ * ((J : ℝ) + 1) := by positivity
      linarith
    have hfinal' : ((J : ℝ) + 1) * (((n : ℝ) + 1) * δ) < ((J : ℝ) + 1) * (2 * R) := by
      linarith
    have hcancel := lt_of_mul_lt_mul_left hfinal' hJpos.le
    push_cast
    rw [div_mul_eq_mul_div, lt_div_iff₀ hδ]
    exact hcancel

end BadDensity

end OpenAI086.Manuscript

#print axioms OpenAI086.Manuscript.entry_rank_summation
#print axioms OpenAI086.Manuscript.harmonic_le_one_add_log
#print axioms OpenAI086.Manuscript.bad_density_chains
