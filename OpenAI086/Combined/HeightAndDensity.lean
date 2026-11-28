import Mathlib

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.CommonGoodHeight
section

/-!
# Section 9.1: a positive proportion of common good heights

For a tuple of up to four core modes, the paper selects a height at
which *every role* passes its good-height predicate. The relevant
finite-set union bound is made explicit here in the four-role case.

Each role is permitted to be bad on at most one eighth of the sampled
heights; at least half the heights are then simultaneously good. This
is the deterministic counting fact underlying the positive success
probability in the subsequent randomized height selection.

This module does not formalize independent random sampling, the fixed
mode expansion, or the Section 9 sparse counting theorem.
-/

namespace OpenAI086

/-- The complement of four bad-height sets has at least half of the
ambient cardinality, provided each bad set occupies at most one eighth. -/
theorem four_roles_common_good_at_least_half
    {α : Type*} [DecidableEq α]
    (heights B₀ B₁ B₂ B₃ : Finset α)
    (h₀ : 8 * B₀.card ≤ heights.card)
    (h₁ : 8 * B₁.card ≤ heights.card)
    (h₂ : 8 * B₂.card ≤ heights.card)
    (h₃ : 8 * B₃.card ≤ heights.card) :
    heights.card ≤ 2 * (heights \ (B₀ ∪ B₁ ∪ B₂ ∪ B₃)).card := by
  let U := B₀ ∪ B₁ ∪ B₂ ∪ B₃
  have hcover : heights ⊆ (heights \ U) ∪ U := by
    intro x hx
    by_cases hU : x ∈ U
    · exact Finset.mem_union.mpr (Or.inr hU)
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hU⟩))
  have hc := Finset.card_le_card hcover
  have hu := Finset.card_union_le (heights \ U) U
  have h01 := Finset.card_union_le B₀ B₁
  have h012 := Finset.card_union_le (B₀ ∪ B₁) B₂
  have h0123 := Finset.card_union_le (B₀ ∪ B₁ ∪ B₂) B₃
  dsimp [U] at hc hu
  omega

/-- If the ambient height set is nonempty, there exists at least one
height good for all four roles under the same density assumptions. -/
theorem four_roles_have_common_good_height
    {α : Type*} [DecidableEq α]
    (heights B₀ B₁ B₂ B₃ : Finset α)
    (hpos : 0 < heights.card)
    (h₀ : 8 * B₀.card ≤ heights.card)
    (h₁ : 8 * B₁.card ≤ heights.card)
    (h₂ : 8 * B₂.card ≤ heights.card)
    (h₃ : 8 * B₃.card ≤ heights.card) :
    ∃ x ∈ heights, x ∉ B₀ ∧ x ∉ B₁ ∧ x ∉ B₂ ∧ x ∉ B₃ := by
  have h := four_roles_common_good_at_least_half
    heights B₀ B₁ B₂ B₃ h₀ h₁ h₂ h₃
  have hcardpos : 0 < (heights \ (B₀ ∪ B₁ ∪ B₂ ∪ B₃)).card := by
    omega
  have hne : (heights \ (B₀ ∪ B₁ ∪ B₂ ∪ B₃)).Nonempty :=
    Finset.card_pos.mp hcardpos
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxH, hxBad⟩ := Finset.mem_sdiff.mp hx
  have hx0 : x ∉ B₀ := by
    intro h0
    exact hxBad (by simp [h0])
  have hx1 : x ∉ B₁ := by
    intro h1
    exact hxBad (by simp [h1])
  have hx2 : x ∉ B₂ := by
    intro h2
    exact hxBad (by simp [h2])
  have hx3 : x ∉ B₃ := by
    intro h3
    exact hxBad (by simp [h3])
  exact ⟨x, hxH, hx0, hx1, hx2, hx3⟩

end OpenAI086

end

-- Original module: OpenAI086.HeightBinsOneDim
section

/-!
# Lemma 3.5: the one-dimensional coefficient-ratio mechanism

The full height-bins lemma (PDF pages 13--14) uses rational linear
relations in arbitrary finite dimension and a count of occupied dyadic
bins. Here we verify the entire elementary ratio step for one real
frequency and coefficient magnitudes in `[1/B, B]`.

For nonzero rationals of height at most `B`, this coefficient condition
follows from the numerator/denominator bounds. Its conclusion is the
`B²` width of the unique logarithmic cluster in dimension one.

This does not establish the full multi-dimensional Lemma 3.5.
-/

namespace OpenAI086

/-- A bounded coefficient and a coefficient bounded below by `1/B`
produce outputs within multiplicative factor `B²`, regardless of how
large or small the unrestricted real frequency `ξ` is. -/
theorem one_dim_height_ratio
    (B a b ξ : ℝ) (hB : 1 ≤ B)
    (ha : |a| ≤ B) (hb : 1 / B ≤ |b|) :
    |a * ξ| ≤ B ^ 2 * |b * ξ| := by
  have hBpos : 0 < B := by linarith
  have hmul : 1 ≤ B * |b| := by
    exact (div_le_iff₀ hBpos).mp hb
  have hscale : B ≤ B ^ 2 * |b| := by
    calc
      B = B * 1 := by ring
      _ ≤ B * (B * |b|) :=
        mul_le_mul_of_nonneg_left hmul (le_of_lt hBpos)
      _ = B ^ 2 * |b| := by ring
  calc
    |a * ξ| = |a| * |ξ| := abs_mul a ξ
    _ ≤ (B ^ 2 * |b|) * |ξ| :=
      mul_le_mul_of_nonneg_right (ha.trans hscale) (abs_nonneg ξ)
    _ = B ^ 2 * |b * ξ| := by rw [abs_mul]; ring

/-- Any two coefficients in the same height-budget range yield
comparable evaluations in *both* directions, even when `ξ = 0`. -/
theorem one_dim_height_ratio_symmetric
    (B a b ξ : ℝ) (hB : 1 ≤ B)
    (ha0 : 1 / B ≤ |a|) (ha1 : |a| ≤ B)
    (hb0 : 1 / B ≤ |b|) (hb1 : |b| ≤ B) :
    |a * ξ| ≤ B ^ 2 * |b * ξ| ∧
      |b * ξ| ≤ B ^ 2 * |a * ξ| := by
  exact ⟨one_dim_height_ratio B a b ξ hB ha1 hb0,
         one_dim_height_ratio B b a ξ hB hb1 ha0⟩

end OpenAI086

end

-- Original module: OpenAI086.InitialBadHeightCount
section

/-!
# Lemma 8.6: exact number of automatically bad initial heights

The manuscript declares every height h < Δ bad. These are additional
to the shifted-window count in the V10--V12 bridge. We count them
exactly rather than adding an unspecified O(Δ) error.
-/

namespace OpenAI086

/-- Number of indices `h < J` lying in the initial bad-height zone
`h < lag`, expressed as a real sum for direct use in density budgets. -/
theorem initial_bad_height_exact (J lag : ℕ) :
    (∑ h ∈ Finset.range J,
      if h < lag then (1 : ℝ) else 0) = (min J lag : ℝ) := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : J < lag
      · have hm : min (J + 1) lag = min J lag + 1 := by omega
        simp only [if_pos h, hm, Nat.cast_add, Nat.cast_one]
        ring
      · have hm : min (J + 1) lag = min J lag := by omega
        simp only [if_neg h, hm, add_zero]

/-- An initial height is bad by definition, regardless of the main
rank/gap and exceptional-density tests. This inequality is valid for
any additional nonnegative bad-height indicator on later heights. -/
theorem initial_bad_height_lower_bound (J lag : ℕ)
    (b : ℕ → ℝ) (hnonneg : ∀ h, 0 ≤ b h) :
    (min J lag : ℝ) ≤
      ∑ h ∈ Finset.range J,
        (if h < lag then (1 : ℝ) else b h) := by
  have hterm :
      (∑ h ∈ Finset.range J,
        if h < lag then (1 : ℝ) else 0) ≤
      ∑ h ∈ Finset.range J,
        (if h < lag then (1 : ℝ) else b h) := by
    apply Finset.sum_le_sum
    intro h _
    by_cases hh : h < lag
    · simp [hh]
    · simpa [hh] using hnonneg h
  rw [initial_bad_height_exact] at hterm
  exact hterm

end OpenAI086

end
