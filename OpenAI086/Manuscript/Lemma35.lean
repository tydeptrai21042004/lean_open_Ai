import OpenAI086.Manuscript.Lemma82

/-!
# Lemma 3.5 (1) of the manuscript (p. 13): height bins

Let `E = {|a·ξ| : a of height at most H, a·ξ ≠ 0}` for a finite family of coefficient
vectors.  With `R = sepC I H` (the separation factor of `Tiny.separated_card`):

* `greedy_cover`: a finite set of positive reals in which every `R`-separated chain has at
  most `d` elements is covered by at most `d` intervals `[c, R c]` with `c ∈ E`;
* `height_bins_cover`: **(1), first part** — `E` lies in at most `d = card I` intervals of
  logarithmic length `log₂ R`;
* `height_bins_count`: **(1), second part** — `E` meets at most `d (log₂ R + 2)` dyadic bins.

`log₂ R` is polynomial in `d` and `log(2H)` (via `Cramer.cst`); parts (2) and (3) are in
`Lemma35Scales.lean`.
-/

namespace OpenAI086.Manuscript.Tiny

open Finset Cramer
open scoped Classical

noncomputable section

/-- `R`-separation of a finite set of reals. -/
def Sep (R : ℝ) (S : Finset ℝ) : Prop := ∀ x ∈ S, ∀ y ∈ S, x < y → R * x < y

/-- The greedy cover by separated left endpoints. -/
theorem greedy_aux (R : ℝ) (hR : 1 ≤ R) : ∀ (n : ℕ) (E : Finset ℝ), E.card ≤ n →
    (∀ x ∈ E, 0 < x) → ∃ S ⊆ E, Sep R S ∧ ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c := by
  intro n
  induction n with
  | zero =>
    intro E hE _
    have h0 : E = ∅ := card_eq_zero.mp (Nat.le_zero.mp hE)
    refine ⟨∅, empty_subset _, fun x hx => absurd hx (notMem_empty x), fun x hx => ?_⟩
    rw [h0] at hx
    exact absurd hx (notMem_empty x)
  | succ n ih =>
    intro E hE hpos
    by_cases hne : E.Nonempty
    · set s := E.min' hne with hs
      have hsE : s ∈ E := min'_mem E hne
      have hsle : ∀ x ∈ E, s ≤ x := fun x hx => min'_le E x hx
      set E' := E.filter (fun x => R * s < x) with hE'
      have hss : E' ⊂ E := by
        refine filter_ssubset.mpr ⟨s, hsE, ?_⟩
        show ¬ R * s < s
        intro h2
        have h1 := hpos s hsE
        nlinarith
      have hcard : E'.card ≤ n := by
        have h1 := card_lt_card hss
        omega
      obtain ⟨S', hS'E, hS'sep, hS'cov⟩ := ih E' hcard fun x hx => hpos x (mem_filter.mp hx).1
      have hsS' : s ∉ S' := by
        intro h
        have h1 : R * s < s := (mem_filter.mp (hS'E h)).2
        have h2 := hpos s hsE
        nlinarith
      refine ⟨insert s S', ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hsE
        · exact (mem_filter.mp (hS'E hx)).1
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx'
        · rcases mem_insert.mp hy with rfl | hy'
          · exact absurd hxy (lt_irrefl _)
          · exact (mem_filter.mp (hS'E hy')).2
        · rcases mem_insert.mp hy with rfl | hy'
          · have h1 := hsle x (mem_filter.mp (hS'E hx')).1
            exact absurd hxy (not_lt.mpr h1)
          · exact hS'sep x hx' y hy' hxy
      · intro x hx
        by_cases h : x ≤ R * s
        · exact ⟨s, mem_insert_self s S', hsle x hx, h⟩
        · obtain ⟨c, hc, h1, h2⟩ := hS'cov x (mem_filter.mpr ⟨hx, not_le.mp h⟩)
          exact ⟨c, mem_insert_of_mem hc, h1, h2⟩
    · have h0 : E = ∅ := not_nonempty_iff_eq_empty.mp hne
      refine ⟨∅, empty_subset _, fun x hx => absurd hx (notMem_empty x), fun x hx => ?_⟩
      rw [h0] at hx
      exact absurd hx (notMem_empty x)

theorem greedy_cover {R : ℝ} (hR : 1 ≤ R) (E : Finset ℝ) (hpos : ∀ x ∈ E, 0 < x) {d : ℕ}
    (hchain : ∀ S ⊆ E, Sep R S → S.card ≤ d) :
    ∃ S ⊆ E, S.card ≤ d ∧ ∀ x ∈ E, ∃ c ∈ S, c ≤ x ∧ x ≤ R * c := by
  obtain ⟨S, hSE, hsep, hcov⟩ := greedy_aux R hR E.card E le_rfl hpos
  exact ⟨S, hSE, hchain S hSE hsep, hcov⟩

variable {I : Type*} [Fintype I]

/-- The nonzero evaluation magnitudes of a finite family of coefficient vectors. -/
def evals (Θ : I → ℝ) (A : Finset (I → ℚ)) : Finset ℝ :=
  (A.filter fun a => ev Θ a ≠ 0).image fun a => |ev Θ a|

theorem evals_pos (Θ : I → ℝ) (A : Finset (I → ℚ)) : ∀ x ∈ evals Θ A, 0 < x := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact abs_pos.mpr (mem_filter.mp ha).2

theorem one_le_sepC (H : ℕ) : (1 : ℝ) ≤ sepC I H := by
  unfold sepC
  have h : (0 : ℝ) ≤ (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) := by positivity
  linarith

/-- Separated chains of evaluations have at most `card I` elements. -/
theorem evals_chain {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (A : Finset (I → ℚ))
    (hA : ∀ a ∈ A, VH H a) : ∀ S ⊆ evals Θ A, Sep (sepC I H) S → S.card ≤ Fintype.card I := by
  intro S hSE hsep
  have hpick : ∀ x ∈ evals Θ A, ∃ a : I → ℚ, VH H a ∧ ev Θ a ≠ 0 ∧ |ev Θ a| = x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, h2⟩ := mem_filter.mp ha
    exact ⟨a, hA a h1, h2, rfl⟩
  choose! pick hpick using hpick
  set e := S.orderEmbOfFin rfl
  let v : ℕ → I → ℚ := fun n => if h : n < S.card then pick (e ⟨n, h⟩) else 0
  have hv : ∀ n (h : n < S.card), v n = pick (e ⟨n, h⟩) := fun n h => dif_pos h
  have hmem : ∀ n (h : n < S.card), e ⟨n, h⟩ ∈ evals Θ A :=
    fun n h => hSE (S.orderEmbOfFin_mem rfl ⟨n, h⟩)
  have h := separated_card hH Θ v (range S.card) (fun i hi => by
      have h1 := mem_range.mp hi
      rw [hv i h1]
      exact (hpick _ (hmem i h1)).1)
    (fun i hi => by
      have h1 := mem_range.mp hi
      rw [hv i h1]
      exact abs_pos.mpr (hpick _ (hmem i h1)).2.1)
    (fun i hi j hj hij => by
      have h1 := mem_range.mp hi
      have h2 := mem_range.mp hj
      rw [hv i h1, hv j h2, (hpick _ (hmem i h1)).2.2, (hpick _ (hmem j h2)).2.2]
      have h3 : e ⟨i, h1⟩ < e ⟨j, h2⟩ := e.strictMono (Fin.mk_lt_mk.mpr hij)
      exact hsep _ (S.orderEmbOfFin_mem rfl _) _ (S.orderEmbOfFin_mem rfl _) h3)
  rwa [card_range] at h

/-- **Lemma 3.5 (1), cover.**  The nonzero evaluation magnitudes lie in at most `d` intervals
`[c, R c]`, `R = sepC I H`; in logarithmic scale each has length `log₂ R`. -/
theorem height_bins_cover {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (A : Finset (I → ℚ))
    (hA : ∀ a ∈ A, VH H a) :
    ∃ S ⊆ evals Θ A, S.card ≤ Fintype.card I ∧
      ∀ x ∈ evals Θ A, ∃ c ∈ S, c ≤ x ∧ x ≤ sepC I H * c :=
  greedy_cover (one_le_sepC H) _ (evals_pos Θ A) (evals_chain hH Θ A hA)

/-- The dyadic bin of a positive real. -/
def bin (x : ℝ) : ℤ := ⌊Real.logb 2 x⌋

/-- One interval `[c, R c]` meets at most `log₂ R + 2` dyadic bins. -/
theorem bins_in_interval {R c : ℝ} (hR : 1 ≤ R) (hc : 0 < c) (T : Finset ℝ)
    (hT : ∀ x ∈ T, c ≤ x ∧ x ≤ R * c) :
    ((T.image bin).card : ℝ) ≤ Real.logb 2 R + 2 := by
  have hsub : T.image bin ⊆ Icc (bin c) ⌊Real.logb 2 c + Real.logb 2 R⌋ := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    obtain ⟨h1, h2⟩ := hT x hx
    have hx0 : 0 < x := lt_of_lt_of_le hc h1
    refine mem_Icc.mpr ⟨Int.floor_le_floor (Real.logb_le_logb_of_le (by norm_num) hc h1), ?_⟩
    have h3 : Real.logb 2 x ≤ Real.logb 2 (R * c) :=
      Real.logb_le_logb_of_le (by norm_num) hx0 h2
    rw [Real.logb_mul (by intro h0; linarith) hc.ne'] at h3
    exact Int.floor_le_floor (by linarith)
  have hL : 0 ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR
  have hle : bin c ≤ ⌊Real.logb 2 c + Real.logb 2 R⌋ + 1 :=
    (Int.floor_le_floor (by linarith : Real.logb 2 c ≤ Real.logb 2 c + Real.logb 2 R)).trans
      (Int.le_add_one le_rfl)
  have h1 := card_le_card hsub
  have h2 := Int.card_Icc_of_le hle
  have h3 : (((Icc (bin c) ⌊Real.logb 2 c + Real.logb 2 R⌋).card : ℤ) : ℝ) =
      ((⌊Real.logb 2 c + Real.logb 2 R⌋ : ℤ) : ℝ) + 1 - ((bin c : ℤ) : ℝ) := by
    rw [h2]
    push_cast
    ring
  have h4 : ((⌊Real.logb 2 c + Real.logb 2 R⌋ : ℤ) : ℝ) ≤ Real.logb 2 c + Real.logb 2 R :=
    Int.floor_le _
  have h5 : Real.logb 2 c < ((bin c : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h6 : ((T.image bin).card : ℝ) ≤ ((Icc (bin c) ⌊Real.logb 2 c + Real.logb 2 R⌋).card : ℝ) := by
    exact_mod_cast h1
  have h7 : ((Icc (bin c) ⌊Real.logb 2 c + Real.logb 2 R⌋).card : ℝ) =
      (((Icc (bin c) ⌊Real.logb 2 c + Real.logb 2 R⌋).card : ℤ) : ℝ) :=
    (Int.cast_natCast _).symm
  rw [h7, h3] at h6
  linarith

/-- **Lemma 3.5 (1), bins.**  The nonzero evaluation magnitudes meet at most
`d (log₂ R + 2)` dyadic bins, `d = card I`, `R = sepC I H`. -/
theorem height_bins_count {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (A : Finset (I → ℚ))
    (hA : ∀ a ∈ A, VH H a) :
    (((evals Θ A).image bin).card : ℝ) ≤
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + 2) := by
  obtain ⟨S, hSE, hcard, hcov⟩ := height_bins_cover hH Θ A hA
  have hR := one_le_sepC (I := I) H
  have hL : 0 ≤ Real.logb 2 (sepC I H) + 2 := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hR
    linarith
  -- each element is assigned to one interval of the cover
  let T : ℝ → Finset ℝ := fun c =>
    (evals Θ A).filter fun x => c ≤ x ∧ x ≤ sepC I H * c
  have hsub : (evals Θ A).image bin ⊆ S.biUnion fun c => (T c).image bin := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    obtain ⟨c, hc, h1, h2⟩ := hcov x hx
    exact mem_biUnion.mpr ⟨c, hc, mem_image_of_mem _ (mem_filter.mpr ⟨hx, h1, h2⟩)⟩
  have h1 : ((S.biUnion fun c => (T c).image bin).card : ℝ) ≤
      ∑ c ∈ S, (((T c).image bin).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  have h2 : ∀ c ∈ S, (((T c).image bin).card : ℝ) ≤ Real.logb 2 (sepC I H) + 2 := by
    intro c hc
    exact bins_in_interval hR (evals_pos Θ A c (hSE hc)) (T c) fun x hx => (mem_filter.mp hx).2
  have h3 := card_le_card hsub
  have h3' : (((evals Θ A).image bin).card : ℝ) ≤
      ((S.biUnion fun c => (T c).image bin).card : ℝ) := by exact_mod_cast h3
  have h4 : ∑ c ∈ S, (((T c).image bin).card : ℝ) ≤
      (S.card : ℝ) * (Real.logb 2 (sepC I H) + 2) := by
    have h5 := sum_le_sum h2
    rwa [sum_const, nsmul_eq_mul] at h5
  have h6 : (S.card : ℝ) * (Real.logb 2 (sepC I H) + 2) ≤
      (Fintype.card I : ℝ) * (Real.logb 2 (sepC I H) + 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL
  linarith

end

end OpenAI086.Manuscript.Tiny

#print axioms OpenAI086.Manuscript.Tiny.height_bins_cover
#print axioms OpenAI086.Manuscript.Tiny.height_bins_count
