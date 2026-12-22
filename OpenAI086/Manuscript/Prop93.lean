import Mathlib

/-!
# Proposition 9.3 (p. 89): interpolation and the sum over groups

* `group_sum` — "For nonnegative sequences `m_i^G` and exponents `β_i ≥ 0` with `∑ β_i ≥ 1`,
  `∑_G ∏_i (m_i^G)^{β_i} ≤ ∏_i (∑_G m_i^G)^{β_i}`."
* `interpolate` — "Hölder interpolation between the two inequalities in (34)":
  `∑ N^p ≤ (∑ N)^{1-θ} (∑ N^{p₀})^θ` for `p = 1 - θ + θ p₀`.
* `core_groups` — both combined, with the maximum `M'` expanded over the four roles: from (34) in
  every group, `∑_G ∑_s (N_s^G)^p` is bounded by `L₀^{1-θ} K^θ` times four products of the sums
  `∑_G M_i^G`.

The amplitude-gap sums and the final cell minimum are the older `v211_*` and
`v23831_core_spatial_min`.
-/

namespace OpenAI086.Manuscript.Core

open Finset

noncomputable section

/-- **Summation over groups.** -/
theorem group_sum {ι Γ : Type*} (I : Finset ι) (S : Finset Γ) (m : ι → Γ → ℝ) (β : ι → ℝ)
    (hm : ∀ i ∈ I, ∀ g ∈ S, 0 ≤ m i g) (hβ : ∀ i ∈ I, 0 ≤ β i) (hsum : 1 ≤ ∑ i ∈ I, β i) :
    ∑ g ∈ S, ∏ i ∈ I, m i g ^ β i ≤ ∏ i ∈ I, (∑ g ∈ S, m i g) ^ β i := by
  set M : ι → ℝ := fun i => ∑ g ∈ S, m i g with hM
  set b : ℝ := ∑ i ∈ I, β i with hb
  have hb0 : 0 < b := by linarith
  have hM0 : ∀ i ∈ I, 0 ≤ M i := fun i hi => Finset.sum_nonneg (hm i hi)
  have hle : ∀ i ∈ I, ∀ g ∈ S, m i g ≤ M i := fun i hi g hg =>
    Finset.single_le_sum (hm i hi) hg
  set x : ι → Γ → ℝ := fun i g => m i g / M i with hx
  have hx0 : ∀ i ∈ I, ∀ g ∈ S, 0 ≤ x i g := fun i hi g hg => div_nonneg (hm i hi g hg) (hM0 i hi)
  have hx1 : ∀ i ∈ I, ∀ g ∈ S, x i g ≤ 1 := fun i hi g hg =>
    div_le_one_of_le₀ (hle i hi g hg) (hM0 i hi)
  have hxsum : ∀ i ∈ I, ∑ g ∈ S, x i g ≤ 1 := by
    intro i _
    show ∑ g ∈ S, m i g / M i ≤ 1
    rw [← Finset.sum_div]
    exact div_self_le_one (M i)
  -- `m = M x`, also when `M = 0`
  have hmx : ∀ i ∈ I, ∀ g ∈ S, m i g ^ β i = M i ^ β i * x i g ^ β i := by
    intro i hi g hg
    rw [← Real.mul_rpow (hM0 i hi) (hx0 i hi g hg)]
    congr 1
    show m i g = M i * (m i g / M i)
    by_cases h0 : M i = 0
    · have h1 : m i g = 0 := le_antisymm ((hle i hi g hg).trans h0.le) (hm i hi g hg)
      rw [h1, h0]
      simp
    · rw [mul_div_cancel₀ _ h0]
  -- weights `β_i / b`
  have hw0 : ∀ i ∈ I, 0 ≤ β i / b := fun i hi => div_nonneg (hβ i hi) hb0.le
  have hw1 : ∑ i ∈ I, β i / b = 1 := by
    rw [← Finset.sum_div]
    exact div_self hb0.ne'
  have hpt : ∀ g ∈ S, ∏ i ∈ I, x i g ^ β i ≤ ∑ i ∈ I, β i / b * x i g := by
    intro g hg
    calc ∏ i ∈ I, x i g ^ β i ≤ ∏ i ∈ I, x i g ^ (β i / b) :=
          Finset.prod_le_prod₀ (fun i hi => Real.rpow_nonneg (hx0 i hi g hg) _) fun i hi =>
            Real.rpow_le_rpow_of_exponent_ge' (hx0 i hi g hg) (hx1 i hi g hg) (hw0 i hi)
              (div_le_self (hβ i hi) hsum)
      _ ≤ ∑ i ∈ I, β i / b * x i g :=
          Real.geom_mean_le_arith_mean_weighted I _ _ hw0 hw1 fun i hi => hx0 i hi g hg
  have hone : ∑ g ∈ S, ∏ i ∈ I, x i g ^ β i ≤ 1 := by
    calc ∑ g ∈ S, ∏ i ∈ I, x i g ^ β i ≤ ∑ g ∈ S, ∑ i ∈ I, β i / b * x i g :=
          Finset.sum_le_sum hpt
      _ = ∑ i ∈ I, β i / b * ∑ g ∈ S, x i g := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i ∈ I, β i / b * 1 := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hxsum i hi) (hw0 i hi)
      _ = 1 := by simp only [mul_one, hw1]
  have hP0 : 0 ≤ ∏ i ∈ I, M i ^ β i :=
    Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hM0 i hi) _
  calc ∑ g ∈ S, ∏ i ∈ I, m i g ^ β i
      = ∑ g ∈ S, (∏ i ∈ I, M i ^ β i) * ∏ i ∈ I, x i g ^ β i := by
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i hi => hmx i hi g hg
    _ = (∏ i ∈ I, M i ^ β i) * ∑ g ∈ S, ∏ i ∈ I, x i g ^ β i := (Finset.mul_sum _ _ _).symm
    _ ≤ (∏ i ∈ I, M i ^ β i) * 1 := mul_le_mul_of_nonneg_left hone hP0
    _ = _ := mul_one _

/-- **Hölder interpolation between the two counts of (34).** -/
theorem interpolate {Sc : Type*} (S : Finset Sc) (N : Sc → ℝ) (hN : ∀ s ∈ S, 0 ≤ N s)
    {p₀ θ : ℝ} (hp₀ : 0 ≤ p₀) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ s ∈ S, N s ^ (1 - θ + θ * p₀) ≤
      (∑ s ∈ S, N s) ^ (1 - θ) * (∑ s ∈ S, N s ^ p₀) ^ θ := by
  have h := group_sum (univ : Finset (Fin 2)) S ![N, fun s => N s ^ p₀] ![1 - θ, θ]
    (by
      intro i _ s hs
      fin_cases i
      · exact hN s hs
      · exact Real.rpow_nonneg (hN s hs) _)
    (by
      intro i _
      fin_cases i
      · exact sub_nonneg.2 hθ1
      · exact hθ)
    (by
      rw [Fin.sum_univ_two]
      show 1 ≤ 1 - θ + θ
      linarith)
  simp only [Fin.prod_univ_two] at h
  have e : ∀ s ∈ S, N s ^ (1 - θ + θ * p₀) = N s ^ (1 - θ) * (N s ^ p₀) ^ θ := by
    intro s hs
    rw [Real.rpow_add_of_nonneg (hN s hs) (sub_nonneg.2 hθ1) (mul_nonneg hθ hp₀),
      ← Real.rpow_mul (hN s hs), mul_comm p₀ θ]
  rw [Finset.sum_congr rfl e]
  exact h

/-- **The sum over groups in Proposition 9.3.**  `N g s` are the tuple counts, `m i g = M_i^G`,
and `h₁, h₂` are the two inequalities of (34) for the pair of roles `i₁, i₂`, with
`M' = max_i M_i^G` attained at a role `j g`. -/
theorem core_groups {Γ Sc : Type*} (G : Finset Γ) (S : Finset Sc) (N : Γ → Sc → ℝ)
    (m : Fin 4 → Γ → ℝ) (i₁ i₂ : Fin 4) (j : Γ → Fin 4) {L₀ K p₀ θ : ℝ}
    (hN : ∀ g ∈ G, ∀ s ∈ S, 0 ≤ N g s) (hm : ∀ i, ∀ g ∈ G, 0 ≤ m i g) (hL₀ : 0 ≤ L₀) (hK : 0 ≤ K)
    (hp₀ : 0 ≤ p₀) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (h₁ : ∀ g ∈ G, ∑ s ∈ S, N g s ≤ L₀ * (m i₁ g * m i₂ g))
    (h₂ : ∀ g ∈ G, ∑ s ∈ S, N g s ^ p₀ ≤ K * m (j g) g ^ (2 * p₀)) :
    ∑ g ∈ G, ∑ s ∈ S, N g s ^ (1 - θ + θ * p₀) ≤
      L₀ ^ (1 - θ) * K ^ θ * ∑ i : Fin 4,
        (∑ g ∈ G, m i₁ g) ^ (1 - θ) * (∑ g ∈ G, m i₂ g) ^ (1 - θ) *
          (∑ g ∈ G, m i g) ^ (2 * p₀ * θ) := by
  have hθ1' : θ ≤ 1 := by linarith
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hC : 0 ≤ L₀ ^ (1 - θ) * K ^ θ := mul_nonneg (Real.rpow_nonneg hL₀ _) (Real.rpow_nonneg hK _)
  -- one group
  have hone : ∀ g ∈ G, ∑ s ∈ S, N g s ^ (1 - θ + θ * p₀) ≤ L₀ ^ (1 - θ) * K ^ θ *
      ∑ i : Fin 4, m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m i g ^ (2 * p₀ * θ) := by
    intro g hg
    have a1 : 0 ≤ m i₁ g := hm i₁ g hg
    have a2 : 0 ≤ m i₂ g := hm i₂ g hg
    have a3 : 0 ≤ m (j g) g := hm (j g) g hg
    have n1 : 0 ≤ ∑ s ∈ S, N g s := Finset.sum_nonneg (hN g hg)
    have n2 : 0 ≤ ∑ s ∈ S, N g s ^ p₀ :=
      Finset.sum_nonneg fun s hs => Real.rpow_nonneg (hN g hg s hs) _
    calc ∑ s ∈ S, N g s ^ (1 - θ + θ * p₀)
        ≤ (∑ s ∈ S, N g s) ^ (1 - θ) * (∑ s ∈ S, N g s ^ p₀) ^ θ :=
          interpolate S (N g) (hN g hg) hp₀ hθ hθ1'
      _ ≤ (L₀ * (m i₁ g * m i₂ g)) ^ (1 - θ) * (K * m (j g) g ^ (2 * p₀)) ^ θ :=
          mul_le_mul (Real.rpow_le_rpow n1 (h₁ g hg) h1θ) (Real.rpow_le_rpow n2 (h₂ g hg) hθ)
            (Real.rpow_nonneg n2 _)
            (Real.rpow_nonneg (mul_nonneg hL₀ (mul_nonneg a1 a2)) _)
      _ = L₀ ^ (1 - θ) * K ^ θ *
            (m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m (j g) g ^ (2 * p₀ * θ)) := by
          rw [Real.mul_rpow hL₀ (mul_nonneg a1 a2), Real.mul_rpow a1 a2,
            Real.mul_rpow hK (Real.rpow_nonneg a3 _), ← Real.rpow_mul a3]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          exact Finset.single_le_sum
            (f := fun i : Fin 4 => m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m i g ^ (2 * p₀ * θ))
            (fun i _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg a1 _) (Real.rpow_nonneg a2 _))
              (Real.rpow_nonneg (hm i g hg) _)) (Finset.mem_univ (j g))
  -- the group sum for each role
  have hrole : ∀ i : Fin 4,
      ∑ g ∈ G, m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m i g ^ (2 * p₀ * θ) ≤
        (∑ g ∈ G, m i₁ g) ^ (1 - θ) * (∑ g ∈ G, m i₂ g) ^ (1 - θ) *
          (∑ g ∈ G, m i g) ^ (2 * p₀ * θ) := by
    intro i
    have h := group_sum (univ : Finset (Fin 3)) G ![m i₁, m i₂, m i] ![1 - θ, 1 - θ, 2 * p₀ * θ]
      (by
        intro l _ g hg
        fin_cases l
        · exact hm i₁ g hg
        · exact hm i₂ g hg
        · exact hm i g hg)
      (by
        intro l _
        fin_cases l
        · exact h1θ
        · exact h1θ
        · exact mul_nonneg (mul_nonneg (by norm_num) hp₀) hθ)
      (by
        rw [Fin.sum_univ_three]
        show 1 ≤ 1 - θ + (1 - θ) + 2 * p₀ * θ
        have : 0 ≤ 2 * p₀ * θ := mul_nonneg (mul_nonneg (by norm_num) hp₀) hθ
        linarith)
    simp only [Fin.prod_univ_three] at h
    exact h
  calc ∑ g ∈ G, ∑ s ∈ S, N g s ^ (1 - θ + θ * p₀)
      ≤ ∑ g ∈ G, L₀ ^ (1 - θ) * K ^ θ *
          ∑ i : Fin 4, m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m i g ^ (2 * p₀ * θ) :=
        Finset.sum_le_sum hone
    _ = L₀ ^ (1 - θ) * K ^ θ * ∑ i : Fin 4, ∑ g ∈ G,
          m i₁ g ^ (1 - θ) * m i₂ g ^ (1 - θ) * m i g ^ (2 * p₀ * θ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrole i) hC

end

end OpenAI086.Manuscript.Core

#print axioms OpenAI086.Manuscript.Core.core_groups
