import OpenAI086.Versioned.PaperV41MainGoal
import OpenAI086.PaperProofs.PaperL1Duality

/-! Native final target. This is a reduction to the paper's four-linear
compact-testing inequality, not an unconditional theorem. No reference
main theorem is available to this module. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory Set

/-- The missing four-linear testing bound with actual Schwartz PV output. -/
def CompactTestingBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c : V24Schwartz, ∀ f : ℝ → ℂ,
    Measurable f → (∀ x, ‖f x‖ ≤ 1) →
    (∃ n : ℕ, ∀ x ∉ Icc (-(n : ℝ)) (n : ℝ), f x = 0) →
    ‖∫ x, f x * v25T a b c x‖ ≤
      C * ‖v24SchwartzEmbedding a‖ * ‖v24SchwartzEmbedding b‖ * ‖v24SchwartzEmbedding c‖

/-- The actual L1-valued Schwartz operator is recovered from compact
four-linear tests; the latter must be derived from the paper's Section 2
outer reduction and Section 10 absorption. -/
theorem schwartz_estimate_of_compact_tests (h : CompactTestingBound)
    (hm : ∀ a b c : V24Schwartz, Measurable (v25T a b c)) : V41SchwartzEstimate := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C,hC,?_⟩
  intro a b c
  have hi : Integrable (v25T a b c) := memLp_one_iff_integrable.mp (v25_T_memLp a b c)
  have hnorm := v28_compact_testing_L1 (v25T a b c) hi (hm a b c) _ (hb a b c)
  change ‖v25ActualL1 a b c‖ ≤ _
  have he : ‖v25ActualL1 a b c‖ = ∫ x, ‖v25T a b c x‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (v25_actual_L1_ae a b c)]
    exact?  
  rw [he]
  exact hnorm

/-- Only the genuine native testing bound and measurability imply the
locked full main goal. No theorem with these premises is called final. -/
theorem full_main_of_compact_tests (h : CompactTestingBound)
    (hm : ∀ a b c : V24Schwartz, Measurable (v25T a b c)) : V41FullMainGoal :=
  v41_full_main_of_schwartz_estimate (schwartz_estimate_of_compact_tests h hm)

end OpenAI086.Native
#print axioms OpenAI086.Native.full_main_of_compact_tests
