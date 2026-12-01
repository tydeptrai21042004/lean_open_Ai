import OpenAI086.Foundations.HilbertPrefixEnergy
import OpenAI086.PaperProofs.PaperLemma33Submodules

/-! Sections 5.5 and 7.4: uniform rolling square budget for actual
nested orthogonal projections on an arbitrary real Hilbert space.
The proof charges each elementary energy increment at most K times,
so the constant is linear in the lag. It does not construct the
localized side stacks or the component graph of Section 8. -/
namespace OpenAI086
open scoped BigOperators RealInnerProductSpace

/-- Exact telescoping of shifted elementary energy increments. -/
theorem v218_shifted_energy (E : ℕ → ℝ) (b N : ℕ) :
    (∑ s ∈ Finset.range N, (E (b+s+1)-E (b+s))) = E (b+N)-E b := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show b+(n+1)=b+n+1 by omega]
    ring

/-- Lag-K telescoping on every finite cutoff, with nonnegative bounded
energy. No depth-count loss. -/
theorem v218_lag_energy (E : ℕ → ℝ) (B : ℝ) (h0 : ∀ n, 0 ≤ E n)
    (hB : ∀ n, E n ≤ B) (N K : ℕ) :
    (∑ s ∈ Finset.range N, (E (s+K)-E s)) ≤ (K:ℝ)*B := by
  induction K with
  | zero => simp
  | succ k ih =>
    have he : (∑ s ∈ Finset.range N, (E (s+(k+1))-E s)) =
        (∑ s ∈ Finset.range N, (E (s+k)-E s)) +
          ∑ s ∈ Finset.range N, (E (k+s+1)-E (k+s)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      rw [show s+(k+1) = k+s+1 by omega, show s+k = k+s by omega]
      ring
    rw [he, v218_shifted_energy]
    push_cast
    linarith [hB (k+N), h0 k]

/-- The genuine projection-energy budget on the Hilbert-space root.
Apply this to the direct-sum projections of inherited partitions. -/
theorem v218_rolling_projection_energy {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (Q : ℕ → X →+ X)
    (hsym : ∀ n u v, ⟪Q n u,v⟫_ℝ = ⟪u,Q n v⟫_ℝ)
    (hid : ∀ n x, Q n (Q n x) = Q n x)
    (hnest : ∀ a b, a ≤ b → ∀ x, Q a (Q b x) = Q a x)
    (x : X) (N K : ℕ) :
    (∑ s ∈ Finset.range N, ‖Q (s+K) x-Q s x‖^2) ≤ (K:ℝ)*‖x‖^2 := by
  have he : ∀ s : ℕ, ‖Q (s+K) x-Q s x‖^2 = ‖Q (s+K) x‖^2-‖Q s x‖^2 :=
    fun s => v19_real_projection_energy Q hsym hid hnest s (s+K) (by omega) x
  simp only [he]
  exact v218_lag_energy (fun n => ‖Q n x‖^2) (‖x‖^2)
    (fun _ => sq_nonneg _) (fun n => v19_real_projection_contract (Q n) (hsym n) (hid n) x) N K

/-- The same conclusion for any selected depths, needed after a cut.
The omitted contributions are nonnegative squared norms. -/
theorem v218_selected_rolling_energy {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (Q : ℕ → X →+ X)
    (hsym : ∀ n u v, ⟪Q n u,v⟫_ℝ = ⟪u,Q n v⟫_ℝ)
    (hid : ∀ n x, Q n (Q n x) = Q n x)
    (hnest : ∀ a b, a ≤ b → ∀ x, Q a (Q b x) = Q a x)
    (x : X) (N K : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range N) :
    (∑ s ∈ S, ‖Q (s+K) x-Q s x‖^2) ≤ (K:ℝ)*‖x‖^2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans
    (v218_rolling_projection_energy Q hsym hid hnest x N K)

/-- Actual nested complex subspaces, rather than a family of maps
supplied with self-adjointness and idempotence hypotheses. This also applies
to Bochner L² with complex Hilbert values. -/
theorem v224_complex_submodule_rolling {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (V : ℕ → Submodule ℂ X)
    [∀ n, (V n).HasOrthogonalProjection] (hV : Monotone V)
    (x : X) (N K : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range N) :
    (∑ s ∈ S, ‖(V (s+K)).starProjection x-(V s).starProjection x‖^2) ≤ (K:ℝ)*‖x‖^2 := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  apply v218_selected_rolling_energy (fun n => (V n).starProjection.toLinearMap.toAddMonoidHom)
  · intro n u v
    change (inner ℂ ((V n).starProjection u) v).re = (inner ℂ u ((V n).starProjection v)).re
    rw [v22_starProjection_symmetric]
  · intro n u
    exact (V n).starProjection_mem_subspace_eq_self ((V n).starProjection_apply_mem u)
  · intro a b hab u
    exact v22_starProjection_nested (V a) (V b) (hV hab) u
  · exact hS

end OpenAI086
