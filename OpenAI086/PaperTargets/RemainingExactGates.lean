import OpenAI086.PaperTargets.BadDensityLemma86

/-! V238.29: statement gates for the local absolute estimate, the two
outer reductions, and both prefix bounds. These assemble existing analytic
proof candidates, not finite-model evidence. -/
namespace OpenAI086
open scoped BigOperators ENNReal
universe u v w
noncomputable section

def V23829Lemma21Goal : Prop :=
  ∀ c0 C0 : ℝ, 0 < c0 → 1 ≤ C0 → V228Lemma21VectorGoal.{u} c0 C0

theorem v23829_lemma21_candidate : V23829Lemma21Goal.{u} := by
  intro c0 C0 hc _
  exact v229_lemma21_vector c0 C0 hc

/-- Both implications in Lemma 2.4. The second uses the fixed admissibility
constants of the continuous kernel reconstruction. This is not a proof of
its premises (Proposition 2.3 and Theorem 2.2). -/
def V23829Lemma24Goal : Prop :=
  (∀ c0 C0 : ℝ, 0 < c0 → 1 ≤ C0 →
    V41NormalizedAbsorptionGoal c0 C0 → V229UniformLocalEstimate c0 C0) ∧
  (V229UniformLocalEstimate (1/6) Native.v106RegularConstant → V41FullMainGoal)

theorem v23829_lemma24_candidate : V23829Lemma24Goal := by
  constructor
  · intro c0 C0 hc _ h
    exact v229_normalized_implies_uniform c0 C0 hc h
  · exact v229_uniform_implies_main

/-- The manuscript also records the weaker upper bound with exponent 2m.
Keep the full chain in a single statement and include the empty product. -/
def V23829Lemma33Goal : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] (T m : ℕ) (R : Type w) [Fintype R]
    (Y : R → Type v) [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace 𝕜 (Y r)]
    (V : ℕ → Fin (T+1) → Submodule 𝕜 X) [∀ i n, (V i n).HasOrthogonalProjection]
    (N : R → Fin (T+1)) (B : (r : R) → X →L[𝕜] Y r) (x : X),
    (∀ i a b, a ≤ b → V i a ≤ V i b) →
    (∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2) →
    V43Lemma33Goal m V N B x ∧
    (m : ℝ)^2*(v20PaperL T)^(2*(m-1))*‖x‖^2 ≤
      (m : ℝ)^2*(v20PaperL T)^(2*m)*‖x‖^2 ∧
    (∀ n : Fin (T+1), v19FiniteProduct
      (fun i k => (V i k).starProjection.toLinearMap.toAddMonoidHom) n 0 x = x)

theorem v23829_lemma33_candidate : V23829Lemma33Goal.{u,v,w} := by
  intro 𝕜 _ X _ _ T m R _ Y _ _ V _ N B x hn hr
  refine ⟨v230_lemma33 m V hn N B hr x, ?_, ?_⟩
  · have hL : 1 ≤ v20PaperL T := by unfold v20PaperL; have h : (0:ℝ) ≤ (Nat.clog 2 (T+1):ℝ) := by positivity; linarith
    have hp : (v20PaperL T)^(2*(m-1)) ≤ (v20PaperL T)^(2*m) :=
      pow_le_pow_right₀ hL (by omega)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg (m:ℝ))) (sq_nonneg ‖x‖)
  · intro n
    rfl

end
end OpenAI086

#print axioms OpenAI086.v23829_lemma21_candidate
#print axioms OpenAI086.v23829_lemma24_candidate
#print axioms OpenAI086.v23829_lemma33_candidate
