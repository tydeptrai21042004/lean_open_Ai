import OpenAI086.Versioned.PaperV44L2Projection
import OpenAI086.PaperProofs.PaperLemma33Submodules
import OpenAI086.Foundations.HilbertPrefixEnergy

/-! Lemma 5.4: actual finite-span greedy fitting in a complex Hilbert
space. The atom set may be infinite; the projection is constructed from
finitely many selected vectors. Detection and the dyadic inheritance
construction are separate analytic obligations. -/
noncomputable section
namespace OpenAI086
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Orthogonal projection onto the span of the selected vectors. -/
def v222Fit (s : Finset X) (x : X) : X :=
  v44Projection (fun a : ↥s => (a : X)) x

theorem v222_span_mono (s t : Finset X) (hst : s ⊆ t) :
    v44ColumnSpan (fun a : ↥s => (a : X)) ≤
      v44ColumnSpan (fun a : ↥t => (a : X)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact Submodule.subset_span ⟨⟨a.val, hst a.property⟩, rfl⟩

theorem v222_fit_moment (s : Finset X) (x a : X) (ha : a ∈ s) :
    inner ℂ (x-v222Fit s x) a = 0 := by
  have hm : a ∈ v44ColumnSpan (fun b : ↥s => (b : X)) :=
    Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩
  rw [inner_sub_left, v222Fit, v44_projection_moment _ _ _ hm, sub_self]

/-- True nested-projection energy identity for the finite selected spans. -/
theorem v222_fit_energy (s t : Finset X) (hst : s ⊆ t) (x : X) :
    ‖v222Fit t x-v222Fit s x‖^2 = ‖v222Fit t x‖^2-‖v222Fit s x‖^2 := by
  let U := v44ColumnSpan (fun a : ↥s => (a : X))
  let V := v44ColumnSpan (fun a : ↥t => (a : X))
  letI : U.HasOrthogonalProjection := by dsimp [U]; infer_instance
  letI : V.HasOrthogonalProjection := by dsimp [V]; infer_instance
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  have hUV : U ≤ V := v222_span_mono s t hst
  have hc : inner ℝ (U.starProjection x) (V.starProjection x) = ‖U.starProjection x‖^2 := by
    change (inner ℂ (U.starProjection x) (V.starProjection x)).re = _
    rw [v22_starProjection_symmetric U x (V.starProjection x),
      v22_starProjection_nested U V hUV x,
      ← v22_starProjection_moment U x (U.starProjection x) (U.starProjection_apply_mem x)]
    simp [inner_self_eq_norm_sq_to_K]
  change ‖V.starProjection x-U.starProjection x‖^2 = _
  rw [norm_sub_sq_real, real_inner_comm (V.starProjection x) (U.starProjection x), hc]
  change _ = ‖V.starProjection x‖^2-‖U.starProjection x‖^2
  ring

theorem v222_fit_contract (s : Finset X) (x : X) : ‖v222Fit s x‖^2 ≤ ‖x‖^2 := by
  let U := v44ColumnSpan (fun a : ↥s => (a : X))
  letI : U.HasOrthogonalProjection := by dsimp [U]; infer_instance
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  change ‖U.starProjection x‖^2 ≤ _
  apply v19_real_projection_contract U.starProjection.toLinearMap.toAddMonoidHom
  · intro a b
    change (inner ℂ (U.starProjection a) b).re = (inner ℂ a (U.starProjection b)).re
    rw [v22_starProjection_symmetric]
  · intro a
    exact U.starProjection_mem_subspace_eq_self (U.starProjection_apply_mem a)

/-- A genuine residual moment pays for a new atom; no energy gain is
assumed. For a normalized private-coordinate column take K = sqrt 2. -/
theorem v222_insert_gain [DecidableEq X] (s : Finset X) (x a : X) (ρ K : ℝ)
    (hρ : 0 < ρ) (hK : 0 < K) (ha : ‖a‖ ≤ K)
    (hm : ρ < ‖inner ℂ (x-v222Fit s x) a‖) :
    (ρ/K)^2 ≤ ‖v222Fit (insert a s) x‖^2-‖v222Fit s x‖^2 := by
  have hnew := v222_fit_moment (insert a s) x a (Finset.mem_insert_self a s)
  have he : inner ℂ (x-v222Fit s x) a =
      inner ℂ (v222Fit (insert a s) x-v222Fit s x) a := by
    rw [inner_sub_left] at hnew ⊢
    rw [sub_eq_zero.mp hnew]
    rw [inner_sub_left]
  have hbound : ρ ≤ ‖v222Fit (insert a s) x-v222Fit s x‖*K :=
    hm.le.trans (by rw [he]; exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
  have hdiv : ρ/K ≤ ‖v222Fit (insert a s) x-v222Fit s x‖ :=
    (div_le_iff₀ hK).2 (by simpa [mul_comm] using hbound)
  have hsq := pow_le_pow_left₀ (div_nonneg hρ.le hK.le) hdiv 2
  have hs : s ⊆ insert a s := fun b hb => Finset.mem_insert_of_mem hb
  rw [v222_fit_energy s (insert a s) hs x] at hsq
  exact hsq

/-- At most N successful additions suffice whenever N times the minimum
energy jump exceeds the total available energy. In particular, the
catalog can be infinite and no dimension bound on X is needed. -/
theorem v222_greedy_fit (A : Set X) (x : X) (ρ K : ℝ) (N : ℕ)
    (hρ : 0 < ρ) (hK : 0 < K) (hA : ∀ a ∈ A, ‖a‖ ≤ K)
    (hN : ‖x‖^2 < (N:ℝ)*(ρ/K)^2) :
    ∃ s : Finset X, (∀ a ∈ s, a ∈ A) ∧ s.card ≤ N ∧
      ∀ a ∈ A, ‖inner ℂ (x-v222Fit s x) a‖ ≤ ρ := by
  classical
  have hstep (n : ℕ) :
      (∃ s : Finset X, (∀ a ∈ s, a ∈ A) ∧ s.card ≤ n ∧
        ∀ a ∈ A, ‖inner ℂ (x-v222Fit s x) a‖ ≤ ρ) ∨
      (∃ s : Finset X, (∀ a ∈ s, a ∈ A) ∧ s.card ≤ n ∧
        (n:ℝ)*(ρ/K)^2 ≤ ‖v222Fit s x‖^2) := by
    induction n with
    | zero =>
      right
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ n ih =>
      rcases ih with ⟨s,hs,hcard,hgood⟩ | ⟨s,hs,hcard,henergy⟩
      · exact Or.inl ⟨s,hs,hcard.trans (Nat.le_succ n),hgood⟩
      · by_cases hgood : ∀ a ∈ A, ‖inner ℂ (x-v222Fit s x) a‖ ≤ ρ
        · exact Or.inl ⟨s,hs,hcard.trans (Nat.le_succ n),hgood⟩
        · push_neg at hgood
          obtain ⟨a,ha,hm⟩ := hgood
          have hnot : a ∉ s := by
            intro has
            rw [v222_fit_moment s x a has, norm_zero] at hm
            linarith
          have hgain := v222_insert_gain s x a ρ K hρ hK (hA a ha) hm
          right
          refine ⟨insert a s, ?_, ?_, ?_⟩
          · intro b hb
            rcases Finset.mem_insert.mp hb with rfl | hb
            · exact ha
            · exact hs b hb
          · rw [Finset.card_insert_of_notMem hnot]
            omega
          · push_cast
            linarith
  rcases hstep N with h | ⟨s,_,_,he⟩
  · exact h
  · exact False.elim ((not_lt_of_ge (he.trans (v222_fit_contract s x))) hN)

/-- Local greedy fitting, conditional only on the local residual detection
implication, not on an assumed energy sequence or existence of the fit.
Specialize X to the augmented Bochner L² space and bad to failure of the
paper's residual norm bound. This does not implement inherited trees. -/
theorem v222_local_fit_of_detection (A : Set X) (x : X) (ρ K : ℝ)
    (bad : X → Prop) (hρ : 0 < ρ) (hK : 0 < K)
    (hA : ∀ a ∈ A, ‖a‖ ≤ K)
    (detect : ∀ s : Finset X, (∀ a ∈ s, a ∈ A) → bad (x-v222Fit s x) →
      ∃ a ∈ A, ρ < ‖inner ℂ (x-v222Fit s x) a‖) :
    ∃ N : ℕ, (N:ℝ) ≤ ‖x‖^2/(ρ/K)^2+1 ∧
      ∃ s : Finset X, s.card ≤ N ∧ (∀ a ∈ s, a ∈ A) ∧
        ¬ bad (x-v222Fit s x) ∧ ‖v222Fit s x‖^2 ≤ ‖x‖^2 := by
  have hp : 0 < (ρ/K)^2 := pow_pos (div_pos hρ hK) 2
  let N := ⌊‖x‖^2/(ρ/K)^2⌋₊ + 1
  have hr : 0 ≤ ‖x‖^2/(ρ/K)^2 := div_nonneg (sq_nonneg _) hp.le
  have hlt : ‖x‖^2/(ρ/K)^2 < (N:ℝ) := by
    dsimp [N]
    push_cast
    exact Nat.lt_floor_add_one _
  have hn : (N:ℝ) ≤ ‖x‖^2/(ρ/K)^2+1 := by
    dsimp [N]
    push_cast
    linarith [Nat.floor_le hr]
  obtain ⟨s,hs,hcard,hgood⟩ := v222_greedy_fit A x ρ K N hρ hK hA ((div_lt_iff₀ hp).mp hlt)
  refine ⟨N,hn,s,hcard,hs,?_,v222_fit_contract s x⟩
  intro hb
  obtain ⟨a,ha,hm⟩ := detect s hs hb
  exact (not_lt_of_ge (hgood a ha)) hm

end OpenAI086
