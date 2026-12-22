import Mathlib

/-!
# Lemma 4.12 (pp. 27–28): the clipping estimates

The proof of Lemma 4.12 truncates each opposing input at height `B` and uses

* `‖h 1{|h|>B}‖_{2,I} ≤ B^{−(q−2)/2}` when `‖h‖_{q,I} ≤ 1` (`tail_two_of_q`),
* `‖u 1{|u|>B}‖_{q′,I} ≤ B^{−(q−2)/q}` when `‖u‖_{2,I} ≤ 1`, `q′ = q/(q−1)` (`tail_q'_of_two`),

and the choice `B ≥ (100 C C₁/δ)^{q/(q−2)}`, which makes the total clipping error
`C C₁ B^{−(q−2)/q}` at most `δ/100` (`clip_choice`).

Both tail estimates come from one pointwise fact: on `{f > B}`, `f^a ≤ B^{a−b} f^b` for `a ≤ b`
(`tail_le`). Integrals are Lebesgue integrals of `ofReal`, so no integrability is needed; with
normalized measure the hypotheses `‖h‖_{q,I} ≤ 1` and `‖u‖_{2,I} ≤ 1` read `∫ f^q ≤ 1`,
`∫ f² ≤ 1`.
-/

namespace OpenAI086.Manuscript.Clipping

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- **The tail estimate**: `∫_{f>B} f^a ≤ B^{a−b} ∫ f^b` for `a ≤ b`. -/
theorem tail_le (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) {a b B : ℝ} (hab : a ≤ b) (hB : 0 < B) :
    ∫⁻ x, ENNReal.ofReal ({x | B < f x}.indicator (fun x => f x ^ a) x) ∂ν ≤
      ENNReal.ofReal (B ^ (a - b)) * ∫⁻ x, ENNReal.ofReal (f x ^ b) ∂ν := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  by_cases hx : B < f x
  · rw [Set.indicator_of_mem (show x ∈ {x | B < f x} from hx),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfx : 0 < f x := hB.trans hx
    calc f x ^ a = f x ^ (a - b) * f x ^ b := by rw [← Real.rpow_add hfx, sub_add_cancel]
      _ ≤ B ^ (a - b) * f x ^ b :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hB hx.le (by linarith))
            (Real.rpow_nonneg hfx.le _)
  · rw [Set.indicator_of_notMem (show x ∉ {x | B < f x} from hx), ENNReal.ofReal_zero]
    exact zero_le

/-- **The `h` tail**: `∫_{f>B} f² ≤ B^{2−q}` when `∫ f^q ≤ 1`. -/
theorem tail_two_of_q (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) {q B : ℝ} (hq : 2 ≤ q) (hB : 0 < B)
    (hnorm : ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂ν ≤ 1) :
    ∫⁻ x, ENNReal.ofReal ({x | B < f x}.indicator (fun x => f x ^ (2 : ℝ)) x) ∂ν ≤
      ENNReal.ofReal (B ^ (2 - q)) := by
  calc _ ≤ ENNReal.ofReal (B ^ (2 - q)) * ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂ν :=
        tail_le ν f hf hq hB
    _ ≤ ENNReal.ofReal (B ^ (2 - q)) * 1 := by gcongr
    _ = _ := mul_one _

/-- **The `u, v` tails**: `∫_{f>B} f^{q′} ≤ B^{q′−2}` when `∫ f² ≤ 1` and `q′ ≤ 2`. -/
theorem tail_q'_of_two (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) {p B : ℝ} (hp : p ≤ 2) (hB : 0 < B)
    (hnorm : ∫⁻ x, ENNReal.ofReal (f x ^ (2 : ℝ)) ∂ν ≤ 1) :
    ∫⁻ x, ENNReal.ofReal ({x | B < f x}.indicator (fun x => f x ^ p) x) ∂ν ≤
      ENNReal.ofReal (B ^ (p - 2)) := by
  calc _ ≤ ENNReal.ofReal (B ^ (p - 2)) * ∫⁻ x, ENNReal.ofReal (f x ^ (2 : ℝ)) ∂ν :=
        tail_le ν f hf hp hB
    _ ≤ ENNReal.ofReal (B ^ (p - 2)) * 1 := by gcongr
    _ = _ := mul_one _

/-- The exponents: `(B^{2−q})^{1/2} = B^{−(q−2)/2}` and, for `q′ = q/(q−1)`,
`(q′ − 2)/q′ = −(q − 2)/q`. -/
theorem exponent_two (q : ℝ) : (2 - q) * (1 / 2) = -(q - 2) / 2 := by ring

theorem exponent_conj {q : ℝ} (hq : 1 < q) :
    (q / (q - 1) - 2) * (q / (q - 1))⁻¹ = -(q - 2) / q := by
  have h1 : q - 1 ≠ 0 := by linarith
  have h2 : q ≠ 0 := by linarith
  first
  | (field_simp; done)
  | (field_simp; ring)

/-- **The choice of the clipping height**: `B ≥ (100 K/δ)^{q/(q−2)}` gives
`K B^{−(q−2)/q} ≤ δ/100`. -/
theorem clip_choice {K δ q B : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hq : 2 < q)
    (hB : (100 * K / δ) ^ (q / (q - 2)) ≤ B) :
    K * B ^ (-(q - 2) / q) ≤ δ / 100 := by
  have hX0 : 0 < 100 * K / δ := div_pos (mul_pos (by norm_num) hK) hδ
  have he0 : 0 < (q - 2) / q := div_pos (by linarith) (by linarith)
  have hXB : (100 * K / δ) ^ ((q - 2) / q)⁻¹ ≤ B := by rwa [inv_div]
  have hB0 : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hXB
  have h1 : 100 * K / δ ≤ B ^ ((q - 2) / q) :=
    calc 100 * K / δ = ((100 * K / δ) ^ ((q - 2) / q)⁻¹) ^ ((q - 2) / q) :=
          (Real.rpow_inv_rpow hX0.le he0.ne').symm
      _ ≤ B ^ ((q - 2) / q) := Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hXB he0.le
  have hK0 : K ≠ 0 := hK.ne'
  have hδ0 : δ ≠ 0 := hδ.ne'
  rw [neg_div, Real.rpow_neg hB0.le]
  calc K * (B ^ ((q - 2) / q))⁻¹ ≤ K * (100 * K / δ)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hX0 h1) hK.le
    _ = δ / 100 := by
        first
        | (field_simp; done)
        | (field_simp; ring)

/-- The clipped form keeps most of the original size: if `|H| > δ` and the clipping error is at
most `δ/4`, the clipped form has magnitude at least `3δ/4`. -/
theorem clipped_lower {H H' δ : ℝ} (hH : δ < |H|) (herr : |H - H'| ≤ δ / 4) :
    3 * δ / 4 ≤ |H'| := by
  have := abs_sub_abs_le_abs_sub H H'
  linarith

end

end OpenAI086.Manuscript.Clipping
