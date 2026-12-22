import OpenAI086.Manuscript.Lemma35

/-!
# Lemma 3.5 (2) and (3) of the manuscript (p. 13)

Scales are `q n = r_n^ℓ`, with `r_n = r₀ 2^{-n}` and `ℓ ∈ {1,2}`; all that is used is
`q n > 0` and `q (n+1) ≤ q n / 2`.  Sums over `n ∈ ℤ` are stated for every finite set `N`
of scales, which gives the bound for the full sum.

* `window_count`: at most `log₂ W + 1` scales have `q n ∈ [A, A W]`;
* `geom_tail`: the scales with `q n ≤ B` add up to at most `2B`;
* `scales_count` — **(2)**: at most `d (log₂ R + log₂(β/α) + 1)` scales `n` have some
  `x ∈ E` with `α ≤ q n · x ≤ β`;
* `scale_sum` — **(3)**: for any choice of one admissible value per scale (in particular the
  maximum), `Σ_n max{q n x : x ∈ E, q n x ≤ ε} ≤ d (log₂ R + 3) ε`.

Here `d = card I` and `R = sepC I H`.

This has the printed form `C(d+1)^4 (log(2B) + log(2β/α))` once `log₂ R = O(d³ log 2B)`.
-/

namespace OpenAI086.Manuscript.Tiny

open Finset Cramer
open scoped Classical

noncomputable section

section Scales

variable {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2)

include hq in
theorem q_decay (n : ℤ) (k : ℕ) : q (n + k) ≤ q n / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : n + ((k + 1 : ℕ) : ℤ) = n + (k : ℤ) + 1 := by push_cast; ring
    rw [e]
    calc q (n + (k : ℤ) + 1) ≤ q (n + k) / 2 := hq _
      _ ≤ q n / 2 ^ k / 2 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = q n / 2 ^ (k + 1) := by rw [pow_succ, div_div]

/-- The offsets from the least element are distinct naturals. -/
theorem offset_inj {T : Finset ℤ} {n0 : ℤ} (h : ∀ n ∈ T, n0 ≤ n) :
    Set.InjOn (fun n => (n - n0).toNat) (T : Set ℤ) := by
  intro n hn m hm hnm
  have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr (h n hn))
  have h2 := Int.toNat_of_nonneg (sub_nonneg.mpr (h m hm))
  have h3 : ((n - n0).toNat : ℤ) = ((m - n0).toNat : ℤ) := congrArg _ hnm
  omega

theorem offset_eq {n0 n : ℤ} (h : n0 ≤ n) : n = n0 + ((n - n0).toNat : ℕ) := by
  have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  omega

include hq0 hq in
/-- **Window count.** -/
theorem window_count (N : Finset ℤ) {A W : ℝ} (hA : 0 < A) (hW : 1 ≤ W) :
    ((N.filter fun n => A ≤ q n ∧ q n ≤ A * W).card : ℝ) ≤ Real.logb 2 W + 1 := by
  set T := N.filter fun n => A ≤ q n ∧ q n ≤ A * W
  have hL : 0 ≤ Real.logb 2 W := Real.logb_nonneg (by norm_num) hW
  by_cases hne : T.Nonempty
  · set n0 := T.min' hne
    have hmin : ∀ n ∈ T, n0 ≤ n := fun n hn => min'_le T n hn
    have hn0 := (mem_filter.mp (min'_mem T hne)).2
    have hbound : ∀ n ∈ T, (n - n0).toNat ≤ ⌊Real.logb 2 W⌋₊ := by
      intro n hn
      set k := (n - n0).toNat
      have h1 := q_decay hq n0 k
      have h2 : n = n0 + (k : ℤ) := offset_eq (hmin n hn)
      have h3 := (mem_filter.mp hn).2.1
      rw [← h2] at h1
      have hk : (0 : ℝ) < 2 ^ k := by positivity
      have h4 : A * 2 ^ k ≤ A * W := by
        have h5 : A ≤ A * W / 2 ^ k := h3.trans (h1.trans
          (div_le_div_of_nonneg_right hn0.2 hk.le))
        rw [le_div_iff₀ hk] at h5
        linarith
      have h6 : (2 : ℝ) ^ k ≤ W := le_of_mul_le_mul_left h4 hA
      refine Nat.le_floor ?_
      refine (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mpr ?_
      rw [Real.rpow_natCast]
      exact h6
    have h1 : T.card = (T.image fun n => (n - n0).toNat).card :=
      (card_image_of_injOn (offset_inj hmin)).symm
    have h2 : T.image (fun n => (n - n0).toNat) ⊆ range (⌊Real.logb 2 W⌋₊ + 1) := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (hbound n hn))
    have h3 := card_le_card h2
    rw [card_range, ← h1] at h3
    have h4 : (T.card : ℝ) ≤ (⌊Real.logb 2 W⌋₊ : ℝ) + 1 := by exact_mod_cast h3
    have h5 := Nat.floor_le hL
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    linarith

theorem geo_half (M : ℕ) : ∑ k ∈ range M, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ M := by
  induction M with
  | zero => rw [range_zero, sum_empty, pow_zero]; ring
  | succ M ih => rw [sum_range_succ, ih, pow_succ]; ring

include hq0 hq in
/-- **Geometric tail.** -/
theorem geom_tail (N : Finset ℤ) {B : ℝ} (hB : 0 < B) :
    ∑ n ∈ N.filter (fun n => q n ≤ B), q n ≤ 2 * B := by
  set T := N.filter fun n => q n ≤ B
  by_cases hne : T.Nonempty
  · set n0 := T.min' hne
    have hmin : ∀ n ∈ T, n0 ≤ n := fun n hn => min'_le T n hn
    have hn0 := (mem_filter.mp (min'_mem T hne)).2
    set φ : ℤ → ℕ := fun n => (n - n0).toNat
    have h1 : ∀ n ∈ T, q n ≤ B * (1 / 2 : ℝ) ^ φ n := by
      intro n hn
      have h2 := q_decay hq n0 (φ n)
      have h3 : n = n0 + (φ n : ℤ) := offset_eq (hmin n hn)
      rw [← h3] at h2
      have hk : (0 : ℝ) < 2 ^ φ n := by positivity
      calc q n ≤ q n0 / 2 ^ φ n := h2
        _ ≤ B / 2 ^ φ n := div_le_div_of_nonneg_right hn0 hk.le
        _ = B * (1 / 2 : ℝ) ^ φ n := by ring
    set M := (T.image φ).sup id + 1
    have hsub : T.image φ ⊆ range M := by
      intro k hk
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk))
    calc ∑ n ∈ T, q n ≤ ∑ n ∈ T, B * (1 / 2 : ℝ) ^ φ n := sum_le_sum h1
      _ = ∑ k ∈ T.image φ, B * (1 / 2 : ℝ) ^ k :=
          (sum_image fun n hn m hm h => offset_inj hmin hn hm h).symm
      _ ≤ ∑ k ∈ range M, B * (1 / 2 : ℝ) ^ k :=
          sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg hB.le (by positivity)
      _ = B * (2 - 2 * (1 / 2 : ℝ) ^ M) := by rw [← mul_sum, geo_half]
      _ ≤ 2 * B := by
          have : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
          nlinarith
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    linarith

end Scales

variable {I : Type*} [Fintype I]

/-- **Lemma 3.5 (2).** -/
theorem scales_count {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (A : Finset (I → ℚ))
    (hA : ∀ a ∈ A, VH H a) {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2)
    (N : Finset ℤ) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ((N.filter fun n => ∃ x ∈ evals Θ A, α ≤ q n * x ∧ q n * x ≤ β).card : ℝ) ≤
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + Real.logb 2 (β / α) + 1) := by
  obtain ⟨S, hSE, hcard, hcov⟩ := height_bins_cover hH Θ A hA
  set R := sepC I H
  have hR : 1 ≤ R := one_le_sepC H
  have hβα : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  set W := R * (β / α)
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hR hβα
  have hR0 : R ≠ 0 := by intro h0; linarith
  have hα0 : α ≠ 0 := hα.ne'
  have hlogW : Real.logb 2 W = Real.logb 2 R + Real.logb 2 (β / α) :=
    Real.logb_mul (by intro h0; linarith) (by intro h0; linarith)
  let Win : ℝ → Finset ℤ := fun c =>
    N.filter fun n => α / (R * c) ≤ q n ∧ q n ≤ α / (R * c) * W
  have hsub : (N.filter fun n => ∃ x ∈ evals Θ A, α ≤ q n * x ∧ q n * x ≤ β) ⊆ S.biUnion Win := by
    intro n hn
    obtain ⟨hnN, x, hx, h1, h2⟩ := mem_filter.mp hn
    obtain ⟨c, hc, h3, h4⟩ := hcov x hx
    have hc0 : 0 < c := evals_pos Θ A c (hSE hc)
    have hRc : 0 < R * c := mul_pos (by linarith) hc0
    have hqn := hq0 n
    refine mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hnN, ?_, ?_⟩⟩
    · rw [div_le_iff₀ hRc]
      calc α ≤ q n * x := h1
        _ ≤ q n * (R * c) := mul_le_mul_of_nonneg_left h4 hqn.le
    · have e : α / (R * c) * W = β / c := by
        show α / (R * c) * (R * (β / α)) = β / c
        have hc0' : c ≠ 0 := hc0.ne'
        first
          | (field_simp; done)
          | (field_simp; ring)
      rw [e, le_div_iff₀ hc0]
      calc q n * c ≤ q n * x := mul_le_mul_of_nonneg_left h3 hqn.le
        _ ≤ β := h2
  have h1 := card_le_card hsub
  have h2 : ((S.biUnion Win).card : ℝ) ≤ ∑ c ∈ S, ((Win c).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  have h3 : ∀ c ∈ S, ((Win c).card : ℝ) ≤ Real.logb 2 W + 1 := by
    intro c hc
    have hc0 : 0 < c := evals_pos Θ A c (hSE hc)
    exact window_count hq0 hq N (div_pos hα (mul_pos (by linarith) hc0)) hW
  have h4 := sum_le_sum h3
  rw [sum_const, nsmul_eq_mul] at h4
  have hL : 0 ≤ Real.logb 2 W + 1 := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hW
    linarith
  have h5 : (S.card : ℝ) * (Real.logb 2 W + 1) ≤ (Fintype.card I : ℝ) * (Real.logb 2 W + 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL
  have h6 : (((N.filter fun n => ∃ x ∈ evals Θ A, α ≤ q n * x ∧ q n * x ≤ β).card : ℕ) : ℝ) ≤
      ((S.biUnion Win).card : ℝ) := by exact_mod_cast h1
  rw [hlogW] at h4 h5
  linarith

/-- **Lemma 3.5 (3).**  `f n` is either `0` or a value `q n · x ≤ ε` with `x ∈ E`; the maximum
of the paper is one such choice. -/
theorem scale_sum {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (A : Finset (I → ℚ))
    (hA : ∀ a ∈ A, VH H a) {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2)
    (N : Finset ℤ) {ε : ℝ} (hε : 0 < ε) (f : ℤ → ℝ)
    (hf : ∀ n, f n = 0 ∨ ∃ x ∈ evals Θ A, f n = q n * x ∧ q n * x ≤ ε) :
    ∑ n ∈ N, f n ≤ (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + 3) * ε := by
  obtain ⟨S, hSE, hcard, hcov⟩ := height_bins_cover hH Θ A hA
  set R := sepC I H
  have hR : 1 ≤ R := one_le_sepC H
  have hLR : 0 ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR
  have hR0 : R ≠ 0 := by intro h0; linarith
  -- the majorant attached to one interval `[c, R c]`
  let h : ℝ → ℤ → ℝ := fun c n =>
    (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) +
      (if q n ≤ ε / (R * c) then q n * (R * c) else 0)
  have hnn : ∀ c ∈ S, ∀ n, 0 ≤ h c n := by
    intro c hc n
    have hc0 : 0 < c := evals_pos Θ A c (hSE hc)
    have hqn := hq0 n
    have a1 : (0 : ℝ) ≤ if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0 := by
      split_ifs
      · exact hε.le
      · exact le_rfl
    have a2 : (0 : ℝ) ≤ if q n ≤ ε / (R * c) then q n * (R * c) else 0 := by
      split_ifs
      · exact (mul_pos hqn (mul_pos (by linarith) hc0)).le
      · exact le_rfl
    exact add_nonneg a1 a2
  have hdom : ∀ n, f n ≤ ∑ c ∈ S, h c n := by
    intro n
    rcases hf n with h0 | ⟨x, hx, hfx, hxe⟩
    · rw [h0]
      exact sum_nonneg fun c hc => hnn c hc n
    · obtain ⟨c, hc, h3, h4⟩ := hcov x hx
      have hc0 : 0 < c := evals_pos Θ A c (hSE hc)
      have hRc : 0 < R * c := mul_pos (by linarith) hc0
      have hqn := hq0 n
      refine le_trans ?_ (single_le_sum (fun c hc => hnn c hc n) hc)
      have hle : q n * x ≤ q n * (R * c) := mul_le_mul_of_nonneg_left h4 hqn.le
      by_cases hsmall : q n ≤ ε / (R * c)
      · have a1 : (0 : ℝ) ≤ if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0 := by
          split_ifs
          · exact hε.le
          · exact le_rfl
        show f n ≤ (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) +
          (if q n ≤ ε / (R * c) then q n * (R * c) else 0)
        rw [if_pos hsmall, hfx]
        linarith
      · have hwin : ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R := by
          refine ⟨(not_le.mp hsmall).le, ?_⟩
          have e : ε / (R * c) * R = ε / c := by
            have hc0' : c ≠ 0 := hc0.ne'
            first
              | (field_simp; done)
              | (field_simp; ring)
          rw [e, le_div_iff₀ hc0]
          calc q n * c ≤ q n * x := mul_le_mul_of_nonneg_left h3 hqn.le
            _ ≤ ε := hxe
        show f n ≤ (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) +
          (if q n ≤ ε / (R * c) then q n * (R * c) else 0)
        rw [if_pos hwin, if_neg hsmall, add_zero, hfx]
        exact hxe
  -- one interval contributes at most `(log₂ R + 3) ε`
  have hone : ∀ c ∈ S, ∑ n ∈ N, h c n ≤ (Real.logb 2 R + 3) * ε := by
    intro c hc
    have hc0 : 0 < c := evals_pos Θ A c (hSE hc)
    have hRc : 0 < R * c := mul_pos (by linarith) hc0
    have hB : 0 < ε / (R * c) := div_pos hε hRc
    rw [sum_add_distrib]
    have s1 : ∑ n ∈ N, (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) =
        ((N.filter fun n => ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R).card : ℝ) * ε := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    have s2 : ∑ n ∈ N, (if q n ≤ ε / (R * c) then q n * (R * c) else 0) =
        (∑ n ∈ N.filter (fun n => q n ≤ ε / (R * c)), q n) * (R * c) := by
      rw [← sum_filter, sum_mul]
    have b1 := window_count hq0 hq N hB hR
    have b2 := geom_tail hq0 hq N hB
    rw [s1, s2]
    have b3 : ((N.filter fun n => ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R).card : ℝ) * ε ≤
        (Real.logb 2 R + 1) * ε := mul_le_mul_of_nonneg_right b1 hε.le
    have b4 : (∑ n ∈ N.filter (fun n => q n ≤ ε / (R * c)), q n) * (R * c) ≤
        2 * (ε / (R * c)) * (R * c) := mul_le_mul_of_nonneg_right b2 hRc.le
    have b5 : 2 * (ε / (R * c)) * (R * c) = 2 * ε := by
      rw [mul_assoc, div_mul_cancel₀ ε hRc.ne']
    linarith
  calc ∑ n ∈ N, f n ≤ ∑ n ∈ N, ∑ c ∈ S, h c n := sum_le_sum fun n _ => hdom n
    _ = ∑ c ∈ S, ∑ n ∈ N, h c n := sum_comm
    _ ≤ ∑ _c ∈ S, (Real.logb 2 R + 3) * ε := sum_le_sum hone
    _ = (S.card : ℝ) * ((Real.logb 2 R + 3) * ε) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card I : ℝ) * ((Real.logb 2 R + 3) * ε) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by linarith) hε.le)
    _ = (Fintype.card I : ℝ) * (Real.logb 2 R + 3) * ε := by ring

end

end OpenAI086.Manuscript.Tiny

#print axioms OpenAI086.Manuscript.Tiny.scales_count
#print axioms OpenAI086.Manuscript.Tiny.scale_sum
