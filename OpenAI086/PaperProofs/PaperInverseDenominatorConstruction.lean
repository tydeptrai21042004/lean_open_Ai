import OpenAI086.PaperProofs.PaperInverseParameterReduction

/-! V238.29: remove the extra common-denominator hypothesis from the
sampled-atom reduction (p.25). The rational height supplies each numerator
and denominator. The product over all d² entries is a common denominator,
including the empty-matrix case. Gevrey lifting and LSS remain open. -/
namespace OpenAI086
open scoped BigOperators
noncomputable section

theorem v23829_chart_denominator (a : V228Chart) (H : ℝ)
    (hh : ∀ i j, V228RatHeight H (a.C i j)) :
    ∃ P : ℕ, 0 < P ∧ (P:ℝ) ≤ H^(a.d*a.d) ∧
      ∃ K : Fin a.d → Fin a.d → ℤ,
        ∀ i j, (K i j:ℝ) = (P:ℝ)*(a.C i j:ℝ) := by
  classical
  let I := Fin a.d × Fin a.d
  have hentry : ∀ k : I, ∃ p : ℤ, ∃ q : ℕ,
      0 < q ∧ |(p:ℝ)| ≤ H ∧ (q:ℝ) ≤ H ∧
      a.C k.1 k.2 = (p:ℚ)/(q:ℚ) := fun k => hh k.1 k.2
  choose p q hpos hnum hden hrat using hentry
  let P : ℕ := ∏ k : I, q k
  have hP : 0 < P := Finset.prod_pos (fun k _ => hpos k)
  have hPH : (P:ℝ) ≤ H^(a.d*a.d) := by
    calc
      (P:ℝ) = ∏ k : I, (q k:ℝ) := by simp [P]
      _ ≤ ∏ _k : I, H := Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) (fun k _ => hden k)
      _ = _ := by simp [I]
  refine ⟨P,hP,hPH,fun i j => p (i,j) * (↑(∏ k ∈ Finset.univ.erase (i,j), q k):ℤ),?_⟩
  intro i j
  let k : I := (i,j)
  let R : ℕ := ∏ l ∈ Finset.univ.erase k, q l
  have he : R * q k = P := Finset.prod_erase_mul _ _ (Finset.mem_univ k)
  have he' : (R:ℝ)*(q k:ℝ) = (P:ℝ) := by exact_mod_cast he
  have hn : (q k:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos k))
  have hrat' : (a.C i j:ℝ) = (p k:ℝ)/(q k:ℝ) := by
    exact_mod_cast (hrat k)
  change ((p k * (R:ℤ):ℤ):ℝ) = _
  rw [hrat', ← he']
  push_cast
  field_simp [hn] <;> ring

/-- Sample reduction with the denominator derived from the original
complexity. It preserves the complexity and all integer samples. -/
theorem v23829_bounded_sample_parameters (a : V228Chart) (c0 H : ℝ)
    (ha : a.complexity c0 H) :
    ∃ P : ℕ, 0 < P ∧ (P:ℝ) ≤ H^(a.d*a.d) ∧
      (v23823ReducedChart a P).complexity c0 H ∧
      0 ≤ (v23823ReducedChart a P).lam ∧ (v23823ReducedChart a P).lam < 1 ∧
      0 ≤ (v23823ReducedChart a P).β ∧ (v23823ReducedChart a P).β < 1 ∧
      (∀ i, 0 ≤ (v23823ReducedChart a P).θ i ∧ (v23823ReducedChart a P).θ i < (P:ℝ)) ∧
      ∀ k : ℤ, (v23823ReducedChart a P).eval (k:ℝ) = a.eval (k:ℝ) := by
  obtain ⟨P,hP,hPH,K,hK⟩ := v23829_chart_denominator a H ha.2.2.1
  obtain ⟨hlam,hlam',hβ,hβ',hθ⟩ := v23823_reduced_bounds a P hP
  exact ⟨P,hP,hPH,(v23823_reduced_complexity a P c0 H).2 ha,
    hlam,hlam',hβ,hβ',hθ,v23823_reduced_samples a P K hK⟩

end
end OpenAI086

#print axioms OpenAI086.v23829_chart_denominator
#print axioms OpenAI086.v23829_bounded_sample_parameters
