import Mathlib

/-!
# Lemma 4.10 of the manuscript (p. 26): the structured, uniform and `L¹` decomposition

The paper's proof is functional analysis on `L²(I)`, with the inverse theorem (Lemma 4.9) as
the only quantitative input. This file formalizes that argument in a real Hilbert space `E`
(for the paper `E = L²(I)` with normalized measure and `⟪f, h⟫ = Re ∫_I f conj h`):

* `NU` plays `‖·‖_{U(I)}`, `N1` plays `‖·‖_{1,I}` (both seminorms; `N1 ≤ ‖·‖₂`).
* `A` is the set of bounded atoms supplied by Lemma 4.9.
* `hinv` is Lemma 4.9 in the dual form used on p. 26: if `h` satisfies
  `⟪v, h⟫ ≤ 1` whenever `‖v‖_{1,I} ≤ σ` (so `‖σ h‖_∞ ≤ 1`) and `‖h‖_U > σ`
  (so `‖σ h‖_U > σ²`), then some atom has `|⟪h, φ⟫| ≥ κ / σ`.

`decomposition` is **Lemma 4.10**: with `M ≥ 2σ/κ`, every `f` with `‖f‖₂ ≤ 1` splits as
`f = s + u + v` with `s` a combination `∑ c_ν φ_ν` of atoms with `∑ |c_ν| ≤ M`
(an element of `convexHull (M • (A ∪ -A) ∪ {0})`), `‖u‖_U ≤ σ` and `‖v‖_{1,I} ≤ 2σ`.
With `σ = τ/2` these are the paper's bounds `‖u‖_U ≤ τ`, `‖v‖_{1,I} ≤ τ`.

The proof is the paper's: if `f` were outside the closure of
`B = M absconv(A) + {‖u‖_U ≤ σ} + {‖v‖₁ ≤ σ}`, Hahn–Banach and the Riesz representation give
`h` with `⟪f, h⟫ > 1 ≥ sup_B ⟪·, h⟫`; then `‖h‖ > 1`, `‖h‖_U > σ`, every atom pairs with `h`
below `1/M`, contradicting `hinv`. An element of `B` within `σ` of `f` gives the splitting.
-/

namespace OpenAI086.Manuscript.Decomposition

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem convex_sublevel (p : Seminorm ℝ E) (r : ℝ) : Convex ℝ {x | p x ≤ r} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_setOf_eq] at hx hy ⊢
  calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := map_add_le_add p _ _
    _ = a * p x + b * p y := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- **Lemma 4.10 (abstract form).** -/
theorem decomposition (NU N1 : Seminorm ℝ E) (hN1 : ∀ x, N1 x ≤ ‖x‖) (A : Set E)
    {σ κ M : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hM0 : 0 < M) (hM : 2 * σ / κ ≤ M)
    (hinv : ∀ h : E, (∀ v, N1 v ≤ σ → inner ℝ v h ≤ 1) → σ < NU h →
      ∃ φ ∈ A, κ / σ ≤ |inner ℝ h φ|)
    (f : E) (hf : ‖f‖ ≤ 1) :
    ∃ s ∈ convexHull ℝ (M • (A ∪ -A) ∪ {0}), ∃ u v : E,
      f = s + u + v ∧ NU u ≤ σ ∧ N1 v ≤ 2 * σ := by
  set S := convexHull ℝ (M • (A ∪ -A) ∪ {0}) with hS
  set B : Set E := S + {u | NU u ≤ σ} + {v | N1 v ≤ σ} with hBdef
  have hB : Convex ℝ B :=
    ((convex_convexHull ℝ _).add (convex_sublevel NU σ)).add (convex_sublevel N1 σ)
  have h0S : (0 : E) ∈ S := subset_convexHull ℝ _ (Or.inr rfl)
  have memB : ∀ s ∈ S, ∀ u, NU u ≤ σ → ∀ v, N1 v ≤ σ → s + u + v ∈ B :=
    fun s hs u hu v hv => add_mem_add (add_mem_add hs hu) hv
  have hσle : NU 0 ≤ σ := by rw [map_zero]; exact hσ.le
  have hσle' : N1 0 ≤ σ := by rw [map_zero]; exact hσ.le
  have hMk : 1 / M ≤ κ / (2 * σ) := by
    rw [div_le_iff₀ hκ] at hM
    rw [div_le_div_iff₀ hM0 (by positivity)]
    linarith
  have hfB : f ∈ closure B := by
    by_contra hne
    obtain ⟨F, c, hFf, hFb⟩ := geometric_hahn_banach_point_closed hB.closure isClosed_closure hne
    have hc : c < 0 := by
      have h := hFb 0 (subset_closure (by simpa using memB 0 h0S 0 hσle 0 hσle'))
      simpa using h
    set k : ℝ := (-c)⁻¹ with hk
    have hk0 : 0 < k := inv_pos.2 (neg_pos.2 hc)
    have hkc : k * (-c) = 1 := inv_mul_cancel₀ (neg_ne_zero.2 hc.ne)
    set ℓ : StrongDual ℝ E := -(k • F) with hℓ
    have hℓx : ∀ x, ℓ x = k * (-F x) := fun x => by
      simp only [hℓ, ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    set h : E := (InnerProductSpace.toDual ℝ E).symm ℓ with hhdef
    have hh : ∀ x, inner ℝ h x = ℓ x := fun x => InnerProductSpace.toDual_symm_apply
    have hfh : 1 < inner ℝ h f := by
      rw [hh, hℓx, ← hkc]
      exact mul_lt_mul_of_pos_left (neg_lt_neg hFf) hk0
    have hbh : ∀ b ∈ B, inner ℝ h b < 1 := by
      intro b hb
      rw [hh, hℓx, ← hkc]
      exact mul_lt_mul_of_pos_left (neg_lt_neg (hFb b (subset_closure hb))) hk0
    -- the `L¹` dual bound
    have hv : ∀ v, N1 v ≤ σ → inner ℝ v h ≤ 1 := by
      intro v hv
      rw [real_inner_comm]
      have := hbh (0 + 0 + v) (memB 0 h0S 0 hσle v hv)
      simp only [zero_add] at this
      exact this.le
    -- `‖h‖ > 1`
    have hnorm : 1 < ‖h‖ := by
      have h1 := real_inner_le_norm h f
      have h2 : ‖h‖ * ‖f‖ ≤ ‖h‖ := mul_le_of_le_one_right (norm_nonneg _) hf
      linarith
    -- `‖h‖_U > σ`
    have hU : σ < NU h := by
      by_contra hle
      push_neg at hle
      have := hbh (0 + h + 0) (memB 0 h0S h hle 0 hσle')
      simp only [zero_add, add_zero] at this
      rw [real_inner_self_eq_norm_sq] at this
      nlinarith [hnorm, norm_nonneg h]
    -- atoms pair with `h` below `1/M`
    obtain ⟨φ, hφA, hφ⟩ := hinv h hv hU
    have hp : inner ℝ h (M • φ) < 1 := by
      have hmem : M • φ ∈ S := subset_convexHull ℝ _
        (Or.inl (smul_mem_smul_set (Or.inl hφA)))
      have := hbh (M • φ + 0 + 0) (memB _ hmem 0 hσle 0 hσle')
      simp only [add_zero] at this
      exact this
    have hn : inner ℝ h (M • -φ) < 1 := by
      have hmem : M • -φ ∈ S := subset_convexHull ℝ _
        (Or.inl (smul_mem_smul_set (Or.inr (Set.neg_mem_neg.2 hφA))))
      have := hbh (M • -φ + 0 + 0) (memB _ hmem 0 hσle 0 hσle')
      simp only [add_zero] at this
      exact this
    rw [inner_smul_right] at hp
    rw [inner_smul_right, inner_neg_right] at hn
    have h1 : inner ℝ h φ < 1 / M := by
      rw [lt_div_iff₀ hM0]
      linarith
    have h2 : -inner ℝ h φ < 1 / M := by
      rw [lt_div_iff₀ hM0]
      linarith
    have habs : |inner ℝ h φ| < 1 / M := abs_lt.2 ⟨by linarith, h1⟩
    have hlt : κ / (2 * σ) < κ / σ := div_lt_div_of_pos_left hκ hσ (by linarith)
    linarith
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hfB σ hσ
  obtain ⟨su, ⟨s, hs, u, hu, rfl⟩, v, hv, rfl⟩ := hb
  refine ⟨s, hs, u, v + (f - (s + u + v)), by abel, hu, ?_⟩
  calc N1 (v + (f - (s + u + v))) ≤ N1 v + N1 (f - (s + u + v)) := map_add_le_add N1 _ _
    _ ≤ σ + ‖f - (s + u + v)‖ := add_le_add hv (hN1 _)
    _ ≤ 2 * σ := by
        rw [← dist_eq_norm]
        linarith

end OpenAI086.Manuscript.Decomposition

#print axioms OpenAI086.Manuscript.Decomposition.decomposition
