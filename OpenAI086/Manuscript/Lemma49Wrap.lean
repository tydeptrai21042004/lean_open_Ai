import Mathlib

/-!
# Lemma 4.9 (p. 23): no wraparound

"There is no wraparound contribution hidden in this comparison. For a nonzero supported cube
choose `x ∈ [0, 1)`, and lift `h_j` as the difference between `x + h_j ∈ [0, 1)` and `x`. Then
`|h_j| ≤ 1`, and every real vertex belongs to `[−3, 4]`. Within that range, reduction modulo 16
lies in `[0, 1)` exactly when the real vertex does."

* `lift_bound` — `x, x + h ∈ [0,1)` gives `|h| ≤ 1`.
* `vertex_range` — with `x ∈ [0,1)` and `|h_j| ≤ 1`, every `x + ω·h` lies in `[−3, 4]`.
* `mod16_mem_iff` — for `y ∈ [−3, 4]`, `y − 16⌊y/16⌋ ∈ [0,1) ↔ y ∈ [0,1)`.
-/

namespace OpenAI086.Manuscript.Wrap

open Set

theorem lift_bound {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    |y - x| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem vertex_range {x h₁ h₂ h₃ : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (h1 : |h₁| ≤ 1) (h2 : |h₂| ≤ 1)
    (h3 : |h₃| ≤ 1) (ω₁ ω₂ ω₃ : Fin 2) :
    x + (ω₁ : ℕ) * h₁ + (ω₂ : ℕ) * h₂ + (ω₃ : ℕ) * h₃ ∈ Icc (-3 : ℝ) 4 := by
  rw [abs_le] at h1 h2 h3
  have b : ∀ (ω : Fin 2) (h : ℝ), -1 ≤ h → h ≤ 1 →
      -1 ≤ (ω : ℕ) * h ∧ (ω : ℕ) * h ≤ 1 := by
    intro ω h hl hu
    fin_cases ω <;> simp <;> constructor <;> linarith
  obtain ⟨a1, a2⟩ := b ω₁ h₁ h1.1 h1.2
  obtain ⟨b1, b2⟩ := b ω₂ h₂ h2.1 h2.2
  obtain ⟨c1, c2⟩ := b ω₃ h₃ h3.1 h3.2
  constructor <;> linarith [hx.1, hx.2]

/-- **Reduction modulo 16 on `[−3, 4]`.** -/
theorem mod16_mem_iff {y : ℝ} (hy : y ∈ Icc (-3 : ℝ) 4) :
    y - 16 * ⌊y / 16⌋ ∈ Ico (0 : ℝ) 1 ↔ y ∈ Ico (0 : ℝ) 1 := by
  rcases le_or_gt 0 y with h0 | h0
  · have hfl : ⌊y / 16⌋ = 0 := by
      rw [Int.floor_eq_iff]
      constructor
      · push_cast
        linarith
      · push_cast
        linarith [hy.2]
    rw [hfl]
    simp
  · have hfl : ⌊y / 16⌋ = -1 := by
      rw [Int.floor_eq_iff]
      constructor
      · push_cast
        linarith [hy.1]
      · push_cast
        linarith
    rw [hfl]
    constructor
    · intro h
      push_cast at h
      exact absurd h.2 (not_lt.2 (by linarith [hy.1]))
    · intro h
      exact absurd h.1 (not_le.2 h0)

end OpenAI086.Manuscript.Wrap
