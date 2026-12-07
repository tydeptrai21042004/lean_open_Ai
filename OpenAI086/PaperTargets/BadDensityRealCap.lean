import OpenAI086.PaperTargets.BadDensityLemma86

/-! V238.29: the corrected statement with the manuscript's real cap M
and H_M defined by its natural floor. Terminal inclusion remains explicit.
The real floor-log cap need not equal the floor-log of the integer cap. -/
namespace OpenAI086
open scoped BigOperators
universe u
noncomputable section

theorem v23829_card_le_floor (k : ℕ) (M : ℝ) (hk : (k:ℝ) ≤ M) :
    k ≤ ⌊M⌋₊ := by
  by_contra h
  have h' : ⌊M⌋₊ + 1 ≤ k := by omega
  have hc : (⌊M⌋₊ : ℝ) + 1 ≤ (k:ℝ) := by exact_mod_cast h'
  linarith [Nat.lt_floor_add_one M]

theorem v23829_log_cap (M : ℝ) (hM : 1 ≤ M) :
    (Int.floor (Real.log (⌊M⌋₊ : ℝ) / Real.log (11/10:ℝ)) : ℝ) ≤
      (Int.floor (Real.log M / Real.log (11/10:ℝ)) : ℝ) := by
  have hn : 1 ≤ ⌊M⌋₊ := v23829_card_le_floor 1 M (by simpa using hM)
  have hp : (0:ℝ) < (⌊M⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊M⌋₊ by omega)
  have hm : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le (by linarith)
  have hb : 0 < Real.log (11/10:ℝ) := Real.log_pos (by norm_num)
  exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hp hm) hb.le)

def V23829Lemma86RealCorrectedGoal : Prop := by
  classical
  exact ∀ (α : Type u) [DecidableEq α] (N J Δ : ℕ) (M δ β A B : ℝ)
    (P C Y : ℕ → ℕ → Finset α) (X : ℕ → Finset α),
    1 ≤ N → 0 < δ → δ < 1 → 0 < β → β < 1 → 1 ≤ Δ → Δ ≤ J → 1 ≤ M →
    0 ≤ A → 0 ≤ B →
    (∀ i < N, ∀ h ≤ J, (P i h).Nonempty ∧ (C i h).Nonempty ∧
      ((P i h).card:ℝ) ≤ M ∧ ((C i h).card:ℝ) ≤ M ∧ P i h ⊆ C i h) →
    (∀ i < N, ∀ h k, h ≤ k → k ≤ J → P i h ⊆ P i k ∧ C i h ⊆ C i k) →
    (∀ i, i+1 < N → ∀ h ≤ J, C i h ⊆ P (i+1) h) →
    (∀ a, (∑ i ∈ Finset.range N, if a ∈ X i then (1:ℝ) else 0) ≤ B) →
    (∀ i < N, ∀ a, a ∉ X i →
      (∑ h ∈ Finset.range (J+1), if a ∈ Y i h then (1:ℝ) else 0) ≤ A) →
    (∀ i < N, ∀ h ≤ J, Disjoint (Y i h) (X i)) →
    (∀ i < N, δ*((J:ℝ)+1) <
      (((Finset.range (J+1)).filter (v228BadHeight P C Y X Δ β i)).card:ℝ)) →
    let L : ℝ := (Int.floor (Real.log M / Real.log (11/10:ℝ)) : ℝ)
    let Q : ℝ := (Δ:ℝ)*(L+1) + β⁻¹*A*finiteHarmonic ⌊M⌋₊
    2*Q/δ ≤ (J:ℝ)+1 → (N:ℝ) < 2/δ*(L+β⁻¹*B*finiteHarmonic ⌊M⌋₊)

theorem v23829_lemma86_real_candidate : V23829Lemma86RealCorrectedGoal.{u} := by
  classical
  intro α inst N J Δ M δ β A B P C Y X hN hδ hδ1 hβ hβ1 hΔ hΔJ hM hA hB hsets hnest hchain hX hY hd hb
  dsimp only
  intro ha
  have hM' : 1 ≤ ⌊M⌋₊ := v23829_card_le_floor 1 M (by simpa using hM)
  have hcap i (hi : i < N) h (hh : h ≤ J) :
      (P i h).Nonempty ∧ (C i h).Nonempty ∧
      (P i h).card ≤ ⌊M⌋₊ ∧ (C i h).card ≤ ⌊M⌋₊ ∧ P i h ⊆ C i h := by
    obtain ⟨hp,hc,hpM,hcM,hs⟩ := hsets i hi h hh
    exact ⟨hp,hc,v23829_card_le_floor _ M hpM,v23829_card_le_floor _ M hcM,hs⟩
  have hl := v23829_log_cap M hM
  have hq := mul_le_mul_of_nonneg_left (add_le_add_right hl 1) (show (0:ℝ) ≤ Δ by positivity)
  have hq' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hq (β⁻¹*A*finiteHarmonic ⌊M⌋₊)) (by norm_num : (0:ℝ) ≤ 2)) hδ.le
  have hs := v23828_lemma86_corrected_candidate α N J Δ ⌊M⌋₊ δ β A B P C Y X
    hN hδ hδ1 hβ hβ1 hΔ hΔJ hM' hA hB hcap hnest hchain hX hY hd hb (hq'.trans ha)
  exact hs.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right hl _) (by positivity))

end
end OpenAI086

#print axioms OpenAI086.v23829_card_le_floor
#print axioms OpenAI086.v23829_log_cap
#print axioms OpenAI086.v23829_lemma86_real_candidate
