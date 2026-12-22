import OpenAI086.Manuscript.Lemma35Scales

/-!
# Lemma 3.5 of the manuscript (p. 13): explicit constant and the two additions

* `cst_le`, `sepC_le`, `logb_sepC_le`: the separation factor `R = sepC I H` satisfies
  `log₂ R ≤ 5 (d+1)³ log₂(2H)`, i.e. `O(d³ log(2B))` as in the proof on p. 14.
* `bins_of_cover`, `scales_of_cover`, `sum_of_cover`: the three counting conclusions for any
  finite set covered by `d` intervals `[c, R c]`.
* `cover_approx`: a set whose elements are within a factor `K` above elements of a covered
  set is covered by the same intervals, with factor `R K`.
* **Suprema of finitely many evaluations** (`sup_mem_evals`): a nonzero maximum of finitely
  many evaluation magnitudes is itself an evaluation magnitude, so all conclusions apply.
* **Euclidean norms with `h` coordinates** (`euclid_between`, `euclid_cover`): such a norm is
  within the factor `√h` above one evaluation magnitude, so the conclusions hold with `R`
  replaced by `R √h`; this adds `d log₂ √h ≤ d log₂ h` to the bounds.
-/

namespace OpenAI086.Manuscript.Tiny

open Finset Cramer
open scoped Classical

noncomputable section

/-! ### The explicit size of `R` -/

theorem cst_le (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : cst d H ≤ (2 * H) ^ (4 * d ^ 2 + 2 * d) := by
  set Z := 2 * H with hZ
  have hHZ : H ≤ Z := by omega
  have hd1 : d + 1 ≤ Z ^ d :=
    (Nat.lt_two_pow_self (n := d)).trans_le (Nat.pow_le_pow_left (by omega) d)
  have hfac : d.factorial ≤ (d + 1) ^ d :=
    (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left (by omega) d)
  have hHd : H ^ d ≤ Z ^ d := Nat.pow_le_pow_left hHZ d
  calc cst d H = H ^ d * (H ^ d * (d.factorial * ((d + 1) * (H ^ d * H ^ d)) ^ d)) := rfl
    _ ≤ Z ^ d * (Z ^ d * ((Z ^ d) ^ d * (Z ^ d * (Z ^ d * Z ^ d)) ^ d)) :=
        Nat.mul_le_mul hHd (Nat.mul_le_mul hHd (Nat.mul_le_mul
          (hfac.trans (Nat.pow_le_pow_left hd1 d))
          (Nat.pow_le_pow_left (Nat.mul_le_mul hd1 (Nat.mul_le_mul hHd hHd)) d)))
    _ = Z ^ (4 * d ^ 2 + 2 * d) := by ring

variable {I : Type*} [Fintype I]

theorem sepC_le {H : ℕ} (hH : 1 ≤ H) :
    sepC I H ≤ (((2 * H) ^ (5 * (Fintype.card I + 1) ^ 3) : ℕ) : ℝ) := by
  set d := Fintype.card I with hd
  set Z := 2 * H with hZ
  have hZ1 : 1 ≤ Z := by omega
  have hc1 := one_le_cst d hH
  have h1 : d * cst d H + 1 ≤ (d + 1) * cst d H := by
    calc d * cst d H + 1 ≤ d * cst d H + cst d H := Nat.add_le_add_left hc1 _
      _ = (d + 1) * cst d H := by ring
  have h2 : (d + 1) * cst d H ≤ Z ^ d * Z ^ (4 * d ^ 2 + 2 * d) :=
    Nat.mul_le_mul ((Nat.lt_two_pow_self (n := d)).trans_le (Nat.pow_le_pow_left (by omega) d))
      (cst_le d hH)
  have h3 : Z ^ d * Z ^ (4 * d ^ 2 + 2 * d) ≤ Z ^ (5 * (d + 1) ^ 3) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hZ1 (by nlinarith [Nat.zero_le (d ^ 3), Nat.zero_le (d ^ 2)])
  have h4 : d * cst d H + 1 ≤ Z ^ (5 * (d + 1) ^ 3) := h1.trans (h2.trans h3)
  have h5 : sepC I H = ((d * cst d H + 1 : ℕ) : ℝ) := by
    unfold sepC
    norm_cast
  rw [h5]
  exact_mod_cast h4

/-- **`log₂ R = O(d³ log(2H))`.** -/
theorem logb_sepC_le {H : ℕ} (hH : 1 ≤ H) :
    Real.logb 2 (sepC I H) ≤ 5 * ((Fintype.card I : ℝ) + 1) ^ 3 * Real.logb 2 (2 * H) := by
  have h1 := sepC_le (I := I) hH
  have h2 := one_le_sepC (I := I) H
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h1
  rw [Nat.cast_pow, Real.logb_pow] at h3
  push_cast at h3
  exact h3

/-! ### The conclusions for any covered set -/

section Cover

variable {E : Finset ℝ} {R : ℝ} {S : Finset ℝ} {d : ℕ}

theorem bins_of_cover (hR : 1 ≤ R) (hS0 : ∀ c ∈ S, 0 < c) (hcard : S.card ≤ d)
    (hcov : ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c) :
    ((E.image bin).card : ℝ) ≤ (d : ℝ) * (Real.logb 2 R + 2) := by
  have hL : 0 ≤ Real.logb 2 R + 2 := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hR
    linarith
  let T : ℝ → Finset ℝ := fun c => E.filter fun x => c ≤ x ∧ x ≤ R * c
  have hsub : E.image bin ⊆ S.biUnion fun c => (T c).image bin := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    obtain ⟨c, hc, h1, h2⟩ := hcov x hx
    exact mem_biUnion.mpr ⟨c, hc, mem_image_of_mem _ (mem_filter.mpr ⟨hx, h1, h2⟩)⟩
  have h1 : ((S.biUnion fun c => (T c).image bin).card : ℝ) ≤
      ∑ c ∈ S, (((T c).image bin).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  have h2 : ∀ c ∈ S, (((T c).image bin).card : ℝ) ≤ Real.logb 2 R + 2 := fun c hc =>
    bins_in_interval hR (hS0 c hc) (T c) fun x hx => (mem_filter.mp hx).2
  have h3 : ((E.image bin).card : ℝ) ≤ ((S.biUnion fun c => (T c).image bin).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have h4 := sum_le_sum h2
  rw [sum_const, nsmul_eq_mul] at h4
  have h5 : (S.card : ℝ) * (Real.logb 2 R + 2) ≤ (d : ℝ) * (Real.logb 2 R + 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL
  linarith

theorem scales_of_cover (hR : 1 ≤ R) (hS0 : ∀ c ∈ S, 0 < c) (hcard : S.card ≤ d)
    (hcov : ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c) {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n)
    (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ((N.filter fun n => ∃ x ∈ E, α ≤ q n * x ∧ q n * x ≤ β).card : ℝ) ≤
      (d : ℝ) * (Real.logb 2 R + Real.logb 2 (β / α) + 1) := by
  have hβα : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  set W := R * (β / α)
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hR hβα
  have hlogW : Real.logb 2 W = Real.logb 2 R + Real.logb 2 (β / α) :=
    Real.logb_mul (by intro h0; linarith) (by intro h0; linarith)
  have hR0 : R ≠ 0 := by intro h0; linarith
  have hα0 : α ≠ 0 := hα.ne'
  let Win : ℝ → Finset ℤ := fun c =>
    N.filter fun n => α / (R * c) ≤ q n ∧ q n ≤ α / (R * c) * W
  have hsub : (N.filter fun n => ∃ x ∈ E, α ≤ q n * x ∧ q n * x ≤ β) ⊆ S.biUnion Win := by
    intro n hn
    obtain ⟨hnN, x, hx, h1, h2⟩ := mem_filter.mp hn
    obtain ⟨c, hc, h3, h4⟩ := hcov x hx
    have hc0 : 0 < c := hS0 c hc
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
  have h3 : ∀ c ∈ S, ((Win c).card : ℝ) ≤ Real.logb 2 W + 1 := fun c hc =>
    window_count hq0 hq N (div_pos hα (mul_pos (by linarith) (hS0 c hc))) hW
  have h4 := sum_le_sum h3
  rw [sum_const, nsmul_eq_mul] at h4
  have hL : 0 ≤ Real.logb 2 W + 1 := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hW
    linarith
  have h5 : (S.card : ℝ) * (Real.logb 2 W + 1) ≤ (d : ℝ) * (Real.logb 2 W + 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL
  have h6 : (((N.filter fun n => ∃ x ∈ E, α ≤ q n * x ∧ q n * x ≤ β).card : ℕ) : ℝ) ≤
      ((S.biUnion Win).card : ℝ) := by exact_mod_cast h1
  rw [hlogW] at h4 h5
  linarith

theorem sum_of_cover (hR : 1 ≤ R) (hS0 : ∀ c ∈ S, 0 < c) (hcard : S.card ≤ d)
    (hcov : ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c) {q : ℤ → ℝ} (hq0 : ∀ n, 0 < q n)
    (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {ε : ℝ} (hε : 0 < ε) (f : ℤ → ℝ)
    (hf : ∀ n, f n = 0 ∨ ∃ x ∈ E, f n = q n * x ∧ q n * x ≤ ε) :
    ∑ n ∈ N, f n ≤ (d : ℝ) * (Real.logb 2 R + 3) * ε := by
  have hLR : 0 ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR
  have hR0 : R ≠ 0 := by intro h0; linarith
  let h : ℝ → ℤ → ℝ := fun c n =>
    (if ε / (R * c) ≤ q n ∧ q n ≤ ε / (R * c) * R then ε else 0) +
      (if q n ≤ ε / (R * c) then q n * (R * c) else 0)
  have hnn : ∀ c ∈ S, ∀ n, 0 ≤ h c n := by
    intro c hc n
    have hc0 := hS0 c hc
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
      have hc0 := hS0 c hc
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
  have hone : ∀ c ∈ S, ∑ n ∈ N, h c n ≤ (Real.logb 2 R + 3) * ε := by
    intro c hc
    have hc0 := hS0 c hc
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
    _ ≤ (d : ℝ) * ((Real.logb 2 R + 3) * ε) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by linarith) hε.le)
    _ = (d : ℝ) * (Real.logb 2 R + 3) * ε := by ring

/-- Values within a factor `K` above a covered set are covered with factor `R K`. -/
theorem cover_approx {E' : Finset ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hcov : ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c)
    (happ : ∀ v ∈ E', ∃ u ∈ E, u ≤ v ∧ v ≤ K * u) :
    ∀ v ∈ E', ∃ c ∈ S, c ≤ v ∧ v ≤ (R * K) * c := by
  intro v hv
  obtain ⟨u, hu, h1, h2⟩ := happ v hv
  obtain ⟨c, hc, h3, h4⟩ := hcov u hu
  refine ⟨c, hc, h3.trans h1, ?_⟩
  calc v ≤ K * u := h2
    _ ≤ K * (R * c) := mul_le_mul_of_nonneg_left h4 hK
    _ = (R * K) * c := by ring

end Cover

/-! ### Suprema of several evaluations -/

/-- A nonzero maximum of finitely many evaluation magnitudes is an evaluation magnitude. -/
theorem sup_mem_evals (Θ : I → ℝ) (A : Finset (I → ℚ)) (T : Finset (I → ℚ)) (hTA : T ⊆ A)
    (hT : T.Nonempty) :
    ∃ a ∈ T, (∀ b ∈ T, |ev Θ b| ≤ |ev Θ a|) ∧ (ev Θ a ≠ 0 → |ev Θ a| ∈ evals Θ A) := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image T (fun b => |ev Θ b|) hT
  exact ⟨a, ha, hmax, fun h0 => mem_image.mpr ⟨a, mem_filter.mpr ⟨hTA ha, h0⟩, rfl⟩⟩

/-! ### Euclidean norms of evaluation vectors -/

/-- A Euclidean norm of `h` numbers is between their largest absolute value and `√h` times it. -/
theorem euclid_between {h : ℕ} (hh : 1 ≤ h) (y : Fin h → ℝ) :
    ∃ j, |y j| ≤ Real.sqrt (∑ i, y i ^ 2) ∧ Real.sqrt (∑ i, y i ^ 2) ≤ Real.sqrt h * |y j| := by
  have hne : (univ : Finset (Fin h)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨j, _, hmax⟩ := exists_max_image univ (fun i => |y i|) hne
  have hsum0 : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  refine ⟨j, ?_, ?_⟩
  · rw [Real.le_sqrt (abs_nonneg _) hsum0, sq_abs]
    exact single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
  · have h1 : ∑ i, y i ^ 2 ≤ (h : ℝ) * |y j| ^ 2 := by
      calc ∑ i, y i ^ 2 ≤ ∑ _i : Fin h, |y j| ^ 2 := sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hmax i (mem_univ i)) 2
        _ = (h : ℝ) * |y j| ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc Real.sqrt (∑ i, y i ^ 2) ≤ Real.sqrt ((h : ℝ) * |y j| ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt h * |y j| := by
          rw [Real.sqrt_mul (Nat.cast_nonneg h), Real.sqrt_sq (abs_nonneg _)]

/-- The Euclidean norm of the evaluations of a family of `h` coefficient vectors. -/
def enorm (Θ : I → ℝ) {h : ℕ} (a : Fin h → I → ℚ) : ℝ := Real.sqrt (∑ i, ev Θ (a i) ^ 2)

/-- The nonzero Euclidean norms for a finite set of families. -/
def enorms (Θ : I → ℝ) {h : ℕ} (Y : Finset (Fin h → I → ℚ)) : Finset ℝ :=
  (Y.filter fun a => enorm Θ a ≠ 0).image (enorm Θ)

/-- All coefficient vectors occurring in the families. -/
def coords {h : ℕ} (Y : Finset (Fin h → I → ℚ)) : Finset (I → ℚ) := Y.biUnion fun a => univ.image a

/-- Each nonzero Euclidean norm is within the factor `√h` above an evaluation magnitude. -/
theorem enorms_approx (Θ : I → ℝ) {h : ℕ} (hh : 1 ≤ h) (Y : Finset (Fin h → I → ℚ)) :
    ∀ v ∈ enorms Θ Y, ∃ u ∈ evals Θ (coords Y), u ≤ v ∧ v ≤ Real.sqrt h * u := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  obtain ⟨haY, hne⟩ := mem_filter.mp ha
  obtain ⟨j, h1', h2'⟩ := euclid_between hh fun i => ev Θ (a i)
  have h1 : |ev Θ (a j)| ≤ Real.sqrt (∑ i, ev Θ (a i) ^ 2) := h1'
  have h2 : Real.sqrt (∑ i, ev Θ (a i) ^ 2) ≤ Real.sqrt h * |ev Θ (a j)| := h2'
  have hj : ev Θ (a j) ≠ 0 := by
    intro h0
    apply hne
    have h3 : Real.sqrt (∑ i, ev Θ (a i) ^ 2) ≤ 0 := by
      rw [h0, abs_zero, mul_zero] at h2
      exact h2
    exact le_antisymm h3 (Real.sqrt_nonneg _)
  refine ⟨|ev Θ (a j)|, mem_image.mpr ⟨a j, mem_filter.mpr ⟨?_, hj⟩, rfl⟩, h1, h2⟩
  exact mem_biUnion.mpr ⟨a, haY, mem_image_of_mem _ (mem_univ j)⟩

theorem one_le_sqrt_nat {h : ℕ} (hh : 1 ≤ h) : (1 : ℝ) ≤ Real.sqrt h := by
  rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg h), one_pow]
  exact_mod_cast hh

/-- **Euclidean norms, cover.**  `d` intervals with factor `R √h`. -/
theorem euclid_cover {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {h : ℕ} (hh : 1 ≤ h)
    (Y : Finset (Fin h → I → ℚ)) (hY : ∀ a ∈ Y, ∀ i, VH H (a i)) :
    ∃ S : Finset ℝ, (∀ c ∈ S, 0 < c) ∧ S.card ≤ Fintype.card I ∧
      ∀ v ∈ enorms Θ Y, ∃ c ∈ S, c ≤ v ∧ v ≤ (sepC I H * Real.sqrt h) * c := by
  have hA : ∀ a ∈ coords Y, VH H a := by
    intro b hb
    obtain ⟨a, haY, hb'⟩ := mem_biUnion.mp hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb'
    exact hY a haY i
  obtain ⟨S, hSE, hcard, hcov⟩ := height_bins_cover hH Θ (coords Y) hA
  exact ⟨S, fun c hc => evals_pos Θ _ c (hSE hc), hcard,
    cover_approx (Real.sqrt_nonneg _) hcov (enorms_approx Θ hh Y)⟩

/-- **Euclidean norms, bins**: at most `d (log₂ R + log₂ √h + 2)` dyadic bins. -/
theorem euclid_bins {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {h : ℕ} (hh : 1 ≤ h)
    (Y : Finset (Fin h → I → ℚ)) (hY : ∀ a ∈ Y, ∀ i, VH H (a i)) :
    (((enorms Θ Y).image bin).card : ℝ) ≤
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) + 2) := by
  obtain ⟨S, hS0, hcard, hcov⟩ := euclid_cover hH Θ hh Y hY
  have hR := one_le_sepC (I := I) H
  have hs := one_le_sqrt_nat hh
  have h1 := bins_of_cover (one_le_mul_of_one_le_of_one_le hR hs) hS0 hcard hcov
  have hlog : Real.logb 2 (sepC I H * Real.sqrt h) =
      Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) :=
    Real.logb_mul (by intro h0; linarith) (by intro h0; linarith)
  rw [hlog] at h1
  linarith

/-- **Euclidean norms, scales.** -/
theorem euclid_scales {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {h : ℕ} (hh : 1 ≤ h)
    (Y : Finset (Fin h → I → ℚ)) (hY : ∀ a ∈ Y, ∀ i, VH H (a i)) {q : ℤ → ℝ}
    (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) :
    ((N.filter fun n => ∃ x ∈ enorms Θ Y, α ≤ q n * x ∧ q n * x ≤ β).card : ℝ) ≤
      (Fintype.card I : ℝ) *
        (Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) + Real.logb 2 (β / α) + 1) := by
  obtain ⟨S, hS0, hcard, hcov⟩ := euclid_cover hH Θ hh Y hY
  have hR := one_le_sepC (I := I) H
  have hs := one_le_sqrt_nat hh
  have h1 := scales_of_cover (one_le_mul_of_one_le_of_one_le hR hs) hS0 hcard hcov hq0 hq N hα hαβ
  have hlog : Real.logb 2 (sepC I H * Real.sqrt h) =
      Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) :=
    Real.logb_mul (by intro h0; linarith) (by intro h0; linarith)
  rw [hlog] at h1
  exact h1

/-- **Euclidean norms, sum of maxima.** -/
theorem euclid_sum {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {h : ℕ} (hh : 1 ≤ h)
    (Y : Finset (Fin h → I → ℚ)) (hY : ∀ a ∈ Y, ∀ i, VH H (a i)) {q : ℤ → ℝ}
    (hq0 : ∀ n, 0 < q n) (hq : ∀ n, q (n + 1) ≤ q n / 2) (N : Finset ℤ) {ε : ℝ} (hε : 0 < ε)
    (f : ℤ → ℝ) (hf : ∀ n, f n = 0 ∨ ∃ x ∈ enorms Θ Y, f n = q n * x ∧ q n * x ≤ ε) :
    ∑ n ∈ N, f n ≤
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) + 3) * ε := by
  obtain ⟨S, hS0, hcard, hcov⟩ := euclid_cover hH Θ hh Y hY
  have hR := one_le_sepC (I := I) H
  have hs := one_le_sqrt_nat hh
  have h1 := sum_of_cover (one_le_mul_of_one_le_of_one_le hR hs) hS0 hcard hcov hq0 hq N hε f hf
  have hlog : Real.logb 2 (sepC I H * Real.sqrt h) =
      Real.logb 2 (sepC I H) + Real.logb 2 (Real.sqrt h) :=
    Real.logb_mul (by intro h0; linarith) (by intro h0; linarith)
  rw [hlog] at h1
  exact h1

/-- `log₂ √h ≤ log₂ h`, so the additions are at most `d log₂ h`, as stated in the paper. -/
theorem logb_sqrt_le {h : ℕ} (hh : 1 ≤ h) :
    Real.logb 2 (Real.sqrt h) ≤ Real.logb 2 h := by
  have h1 := one_le_sqrt_nat hh
  have h2 : Real.sqrt h ≤ h := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg h)]
    have h3 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) h2

end

end OpenAI086.Manuscript.Tiny

#print axioms OpenAI086.Manuscript.Tiny.logb_sepC_le
#print axioms OpenAI086.Manuscript.Tiny.euclid_bins
#print axioms OpenAI086.Manuscript.Tiny.euclid_sum
