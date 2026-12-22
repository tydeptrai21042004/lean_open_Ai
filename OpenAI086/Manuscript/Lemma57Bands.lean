import Mathlib

/-!
# Lemma 5.7 (p. 38), last step, and Proposition 5.8 (p. 38): dyadic bands and minima

* `band_sum` — the end of the proof of Lemma 5.7: "Apply that count to the successive bands
  `2^{−n−1}δ < A_I ≤ 2^{−n}δ`, using threshold `2^{−n−1}δ`." If along a path the number of
  scales with `A_I > δ/2^{n+1}` is at most `F(δ/2^{n+1})` for every `n`, then
  `∑_{A_I ≤ δ} A_I ≤ ∑_n 2^{−n}δ · F(δ/2^{n+1})`.
* `min_sum_le` — Proposition 5.8: "For nonnegative quantities, `min(η, ∑ a_j) ≤ ∑ min(η, a_j)`."
-/

namespace OpenAI086.Manuscript.Bands

open Finset
open scoped ENNReal

noncomputable section

/-- The dyadic band of a value `0 < a ≤ δ`. -/
def band (δ a : ℝ) : ℕ := ⌊Real.logb 2 (δ / a)⌋₊

theorem band_upper {δ a : ℝ} (ha : 0 < a) (haδ : a ≤ δ) : a ≤ δ / 2 ^ band δ a := by
  have hδ : 0 < δ := ha.trans_le haδ
  have h1 : 1 ≤ δ / a := (one_le_div ha).2 haδ
  have h0 : 0 ≤ Real.logb 2 (δ / a) := Real.logb_nonneg one_lt_two h1
  have hfl : ((band δ a : ℕ) : ℝ) ≤ Real.logb 2 (δ / a) := Nat.floor_le h0
  have hp : (2 : ℝ) ^ ((band δ a : ℕ) : ℝ) ≤ δ / a :=
    (Real.le_logb_iff_rpow_le one_lt_two (div_pos hδ ha)).1 hfl
  rw [Real.rpow_natCast] at hp
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ ha, mul_comm] at hp
  exact hp

theorem band_lower {δ a : ℝ} (ha : 0 < a) (haδ : a ≤ δ) : δ / 2 ^ (band δ a + 1) < a := by
  have hδ : 0 < δ := ha.trans_le haδ
  have hlt : Real.logb 2 (δ / a) < ((band δ a + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (Real.logb 2 (δ / a))
    push_cast
    exact this
  have hp : δ / a < (2 : ℝ) ^ ((band δ a + 1 : ℕ) : ℝ) :=
    (Real.logb_lt_iff_lt_rpow one_lt_two (div_pos hδ ha)).1 hlt
  rw [Real.rpow_natCast] at hp
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ ha, mul_comm] at hp
  exact hp

/-- **Summing over dyadic bands.** -/
theorem band_sum {ι : Type*} (s : Finset ι) (A : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i)
    (F : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hcount : ∀ n : ℕ, ((s.filter fun i => δ / 2 ^ (n + 1) < A i).card : ℝ) ≤
      F (δ / 2 ^ (n + 1))) :
    ENNReal.ofReal (∑ i ∈ s.filter (fun i => A i ≤ δ), A i) ≤
      ∑' n : ℕ, ENNReal.ofReal (δ / 2 ^ n * F (δ / 2 ^ (n + 1))) := by
  set s₁ := s.filter fun i => A i ≤ δ with hs₁
  set s₂ := s₁.filter fun i => A i ≠ 0 with hs₂
  have hpos : ∀ i ∈ s₂, 0 < A i ∧ A i ≤ δ := by
    intro i hi
    rw [hs₂, Finset.mem_filter, hs₁, Finset.mem_filter] at hi
    exact ⟨lt_of_le_of_ne (hA i hi.1.1) (Ne.symm hi.2), hi.1.2⟩
  have hF0 : ∀ n : ℕ, 0 ≤ F (δ / 2 ^ (n + 1)) := fun n =>
    le_trans (Nat.cast_nonneg _) (hcount n)
  set t := s₂.image (fun i => band δ (A i)) with ht
  have e1 : ∑ i ∈ s₁, A i = ∑ i ∈ s₂, A i := (Finset.sum_filter_ne_zero s₁).symm
  have e2 : ∑ i ∈ s₂, A i = ∑ n ∈ t, ∑ i ∈ s₂ with band δ (A i) = n, A i :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) A).symm
  have hfib : ∀ n ∈ t, ∑ i ∈ s₂ with band δ (A i) = n, A i ≤ δ / 2 ^ n * F (δ / 2 ^ (n + 1)) := by
    intro n _
    have hsub : (s₂.filter fun i => band δ (A i) = n) ⊆
        s.filter fun i => δ / 2 ^ (n + 1) < A i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hi2 := hpos i hi.1
      have hs : i ∈ s := by
        have h := hi.1
        rw [hs₂, Finset.mem_filter, hs₁, Finset.mem_filter] at h
        exact h.1.1
      rw [Finset.mem_filter]
      refine ⟨hs, ?_⟩
      have := band_lower hi2.1 hi2.2
      rw [hi.2] at this
      exact this
    calc ∑ i ∈ s₂ with band δ (A i) = n, A i
        ≤ ∑ _i ∈ s₂ with band δ (A i) = n, δ / 2 ^ n := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_filter] at hi
          have hi2 := hpos i hi.1
          have := band_upper hi2.1 hi2.2
          rw [hi.2] at this
          exact this
      _ = ((s₂.filter fun i => band δ (A i) = n).card : ℝ) * (δ / 2 ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((s.filter fun i => δ / 2 ^ (n + 1) < A i).card : ℝ) * (δ / 2 ^ n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
            (div_pos hδ (by positivity)).le
      _ ≤ F (δ / 2 ^ (n + 1)) * (δ / 2 ^ n) :=
          mul_le_mul_of_nonneg_right (hcount n) (div_pos hδ (by positivity)).le
      _ = δ / 2 ^ n * F (δ / 2 ^ (n + 1)) := mul_comm _ _
  calc ENNReal.ofReal (∑ i ∈ s₁, A i)
      ≤ ENNReal.ofReal (∑ n ∈ t, δ / 2 ^ n * F (δ / 2 ^ (n + 1))) := by
        rw [e1, e2]
        exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum hfib)
    _ = ∑ n ∈ t, ENNReal.ofReal (δ / 2 ^ n * F (δ / 2 ^ (n + 1))) :=
        ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (div_pos hδ (by positivity)).le (hF0 n)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (δ / 2 ^ n * F (δ / 2 ^ (n + 1))) := ENNReal.sum_le_tsum _

/-- `min(η, a + b) ≤ min(η, a) + min(η, b)` for nonnegative `η, a, b`. -/
theorem min_add_le {η a b : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min η (a + b) ≤ min η a + min η b := by
  have hmb : 0 ≤ min η b := le_min hη hb
  rcases le_total η a with h1 | h1
  · rw [min_eq_left h1]
    linarith [min_le_left η (a + b)]
  · rw [min_eq_right h1]
    rcases le_total η b with h2 | h2
    · rw [min_eq_left h2]
      linarith [min_le_left η (a + b)]
    · rw [min_eq_right h2]
      exact min_le_right _ _

/-- **Proposition 5.8**: `min(η, ∑ a_j) ≤ ∑ min(η, a_j)` for nonnegative `a_j` and `η ≥ 0`. -/
theorem min_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) {η : ℝ} (hη : 0 ≤ η) :
    min η (∑ j ∈ s, a j) ≤ ∑ j ∈ s, min η (a j) := by
  revert ha
  induction s using Finset.induction_on with
  | empty => intro _; simp [hη]
  | insert i s hi ih =>
    intro ha
    have ha' : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc min η (a i + ∑ j ∈ s, a j) ≤ min η (a i) + min η (∑ j ∈ s, a j) :=
          min_add_le hη (ha i (Finset.mem_insert_self i s)) (Finset.sum_nonneg ha')
      _ ≤ min η (a i) + ∑ j ∈ s, min η (a j) := add_le_add le_rfl (ih ha')

end

end OpenAI086.Manuscript.Bands
