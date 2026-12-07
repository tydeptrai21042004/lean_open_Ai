import OpenAI086.PaperProofs.PaperInverseMeshInput

/-! V238.24: a single manuscript-facing target for Lemma 4.8, pp.22--23.
The quantitative bounded-set continuity conclusion makes the manuscript's
continuity assertion explicit. Intervals are affinely normalized to [0,1).
The proof links existing analytic components; kernel verification is pending. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
local instance : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

theorem v23824_cube_power_memLp (f : V23814Circle → ℂ) (hf : MemLp f 2 v23814Haar) :
    v2388Product v23814Haar (fun _ => f) =
      (((v23810U v23814Haar f)^8 : ℝ) : ℂ) := by
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[v23814Haar] g := hf.aestronglyMeasurable.ae_eq_mk
  rw [v23813_product_ae v23814Haar _ _ (fun _ => he), v23813_U_ae v23814Haar f g he]
  exact v23812_cube_power_L2 v23814Haar g
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (v23813_mass_finite v23814Haar g (hf.congr he))

/-- The interval bound is invariant under the choice of measurable representative. -/
theorem v23824_interval_U_ae (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hfin : (∫⁻ x in Set.Ico (0:ℝ) 1, ‖f x‖ₑ^2) < ⊤) :
    v23810U v23814Haar (v23814Extend f) ≤
      (((1/16:ℝ≥0∞) * ∫⁻ x in Set.Ico (0:ℝ) 1, ‖f x‖ₑ^2) ^ (1/2:ℝ)).toReal := by
  let g := hf.mk f
  have he : f =ᵐ[volume] g := hf.ae_eq_mk
  have hr : f =ᵐ[volume.restrict (Set.Ico (0:ℝ) 1)] g := ae_restrict_of_ae he
  have hi : (∫⁻ x in Set.Ico (0:ℝ) 1, ‖f x‖ₑ^2) = (∫⁻ x in Set.Ico (0:ℝ) 1, ‖g x‖ₑ^2) := by
    apply lintegral_congr_ae
    filter_upwards [hr] with x hx
    rw [hx]
  rw [v23813_U_ae v23814Haar _ _ (v23821_extend_ae f g he), hi]
  exact v23814_interval_U g hf.stronglyMeasurable_mk.measurable (hi ▸ hfin)

/-- Complete bundle of the circle statements plus the normalized-interval
bound. The exact source-to-manuscript comparison is recorded separately. -/
def V23824Lemma48Goal : Prop :=
  (v23810U v23814Haar (fun _ => 0) = 0) ∧
  (∀ f : V23814Circle → ℂ, MemLp f 2 v23814Haar →
    0 ≤ v23810U v23814Haar f ∧
    v2388Product v23814Haar (fun _ => f) = (((v23810U v23814Haar f)^8 : ℝ) : ℂ) ∧
    v23810U v23814Haar f ≤ v23813L2 v23814Haar f ∧
    ∀ c : ℂ, v23810U v23814Haar (fun x => c*f x) = ‖c‖*v23810U v23814Haar f) ∧
  (∀ f g : V23814Circle → ℂ, MemLp f 2 v23814Haar → MemLp g 2 v23814Haar →
    v23810U v23814Haar (fun x => f x+g x) ≤ v23810U v23814Haar f+v23810U v23814Haar g ∧
    |v23810U v23814Haar f-v23810U v23814Haar g| ≤
      v23813L2 v23814Haar (fun x => f x-g x)) ∧
  (∀ F : V2383Vertex → V23814Circle → ℂ, (∀ i, MemLp (F i) 2 v23814Haar) →
    ‖v2388Product v23814Haar F‖ ≤ ∏ i, v23813L2 v23814Haar (F i)) ∧
  (∀ F H : V2383Vertex → V23814Circle → ℂ,
    (∀ i, MemLp (F i) 2 v23814Haar) → (∀ i, MemLp (H i) 2 v23814Haar) →
    ∀ M ε : ℝ, 0 ≤ M → 0 ≤ ε →
    (∀ i, v23813L2 v23814Haar (F i) ≤ M) →
    (∀ i, v23813L2 v23814Haar (H i) ≤ M) →
    (∀ i, v23813L2 v23814Haar (fun x => F i x-H i x) ≤ ε) →
    ‖v2388Product v23814Haar F-v2388Product v23814Haar H‖ ≤ 8*ε*M^7) ∧
  (∀ f : ℝ → ℂ, AEStronglyMeasurable f volume →
    (∫⁻ x in Set.Ico (0:ℝ) 1, ‖f x‖ₑ^2) < ⊤ →
    v23810U v23814Haar (v23814Extend f) ≤
      (((1/16:ℝ≥0∞) * ∫⁻ x in Set.Ico (0:ℝ) 1, ‖f x‖ₑ^2) ^ (1/2:ℝ)).toReal)

theorem v23824_lemma48_candidate : V23824Lemma48Goal := by
  refine ⟨v23810_U_zero v23814Haar, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact ⟨v23810_U_nonneg v23814Haar f, v23824_cube_power_memLp f hf,
      v23813_U_le_L2 v23814Haar f hf, fun c => v23810_U_scale v23814Haar c f⟩
  · intro f g hf hg
    exact ⟨v23813_U_triangle_memLp v23814Haar f g hf hg,
      v23813_U_sub_le v23814Haar f g hf hg⟩
  · exact v23814_circle_mixed
  · exact v23813_mixed_difference v23814Haar
  · exact v23824_interval_U_ae

end
end OpenAI086

#print axioms OpenAI086.v23824_cube_power_memLp
#print axioms OpenAI086.v23824_lemma48_candidate

#print axioms OpenAI086.v23824_interval_U_ae
