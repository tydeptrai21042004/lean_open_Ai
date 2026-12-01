import OpenAI086.Section04_QuadraticCharts.ChartTranslation

/-! V115: uniform Fourier return threshold. The threshold is constructed
before the return direction, rather than assuming a sample count or an
error budget chosen separately for each return. The concrete Plancherel,
Fourier-ball volume, chart L¹ bound and quantitative complexity remain
explicit inputs. -/
namespace OpenAI086
open MeasureTheory

/-- The per-sample error may be chosen uniformly for all directions and
all Fourier returns with the given Lipschitz and energy bounds. -/
theorem v115_uniform_fourier_return {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (F : E → ℂ) (x : E) (D δ v energy : ℝ)
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hv : 0 < v)
    (hLip : ∀ a b, ‖F a-F b‖ ≤ D*dist a b)
    (hinitial : 3*δ/4 ≤ ‖F x‖)
    (hvolume : ∀ y, v ≤ (μ (Metric.closedBall y (δ/(100*D)))).toReal)
    (hconst : ∀ y, Integrable ((Metric.closedBall y (δ/(100*D))).indicator
        (fun _ : E => (δ/3)^2)) μ)
    (hi : Integrable (fun z => ‖F z‖^2) μ)
    (henergy : (∫ z, ‖F z‖^2 ∂μ) ≤ energy) :
    ∃ a : ℝ, 0 < a ∧ ∀ ω : E, ∀ e : ℝ, 0 ≤ e → e ≤ a →
      (∀ y : E, ∃ u : ℂ, ‖u‖ = 1 ∧ ‖F (y-ω)-u*F y‖ ≤ e) → ‖ω‖ < 1 := by
  obtain ⟨M,hM,hcontr⟩ := v113_choose_sample_count δ v energy hδ hv
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hden : 0 < 4*(M:ℝ) := by positivity
  let a := δ/(4*(M:ℝ))
  have ha : 0 < a := div_pos hδ hden
  refine ⟨a,ha,?_⟩
  intro ω e he hea hstep
  have hb : (M:ℝ)*e ≤ δ/4 := by
    have he' : e*(4*(M:ℝ)) ≤ δ := (le_div_iff₀ hden).mp hea
    have he'' : 4*((M:ℝ)*e) ≤ δ := by
      calc
        _ = e*(4*(M:ℝ)) := by ring
        _ ≤ δ := he'
    linarith
  have hρ := v113_radius_bounds δ D hδ hδ' hD
  dsimp at hρ
  apply v52_return_bound_from_iterated_samples μ F x ω M D δ (δ/(100*D)) v energy e
    hδ (by linarith) he hρ.2.1 hρ.2.2 hLip hinitial ?_ hb
    (fun j _ => hvolume _) (fun j _ => hconst _) hi henergy hcontr
  intro j _
  have hshift : x-((j+1:ℕ):ℝ) • ω = (x-(j:ℝ) • ω)-ω := by
    rw [Nat.cast_succ, add_smul, one_smul]
    abel
  rw [hshift]
  exact hstep (x-(j:ℝ) • ω)

end OpenAI086
