import OpenAI086.PaperProofs.PaperCubeBoundedApproximation
import OpenAI086.Section04_QuadraticCharts.UniformInverseContract

/-! V238.21: the actual a.e. bounded interval input and normalization
needed before invoking the uniform external inverse theorem on p.23.
The external inverse theorem itself is not proved here. -/
namespace OpenAI086
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators
noncomputable section
local instance : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

theorem v23821_clip_fixed (z : ℂ) (hz : ‖z‖ ≤ 1) : v23820Clip z = z := by
  simp [v23820Clip, max_eq_left hz]

/-- An a.e. strongly measurable unit-bounded function has a Borel,
pointwise unit-bounded representative. This changes no a.e. data. -/
theorem v23821_bounded_rep (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    ∃ g : ℝ → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ f =ᵐ[volume] g := by
  let g := v23820Clip ∘ hf.mk f
  refine ⟨g, v23820_clip_continuous.measurable.comp hf.stronglyMeasurable_mk.measurable,
    fun x => v23820_clip_bound _, ?_⟩
  filter_upwards [hf.ae_eq_mk, hb] with x hx hbx
  change f x = v23820Clip (hf.mk f x)
  rw [← hx, v23821_clip_fixed _ hbx]

/-- The representative map does not pull real Lebesgue null sets back
into positive Haar measure. Use a measurable hull, so the original
exceptional set need not be Borel. -/
theorem v23821_rep_null (S : Set ℝ) (hS : volume S = 0) :
    v23814Haar (v23814Representative ⁻¹' S) = 0 := by
  let T := toMeasurable (volume : Measure ℝ) S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hST : S ⊆ T := subset_toMeasurable _ _
  have hT0 : volume T = 0 := (measure_toMeasurable _ _).trans hS
  have hr : Measurable v23814Representative :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16:ℝ) (-1:ℝ)).measurable
  have hv : (volume : Measure V23814Circle) = (16:ℝ≥0∞) • v23814Haar := by
    simpa [v23814Haar] using (AddCircle.volume_eq_smul_haarAddCircle (T:=(16:ℝ)))
  have hhaar : v23814Haar = (1/16:ℝ≥0∞) • (volume : Measure V23814Circle) := by
    rw [hv, smul_smul]; norm_num
  have hpre : volume (v23814Representative ⁻¹' T) = 0 := by
    rw [AddCircle.add_projection_respects_measure (16:ℝ) (-1:ℝ) (hT.preimage hr)]
    apply measure_mono_null _ hT0
    intro x hx
    have hwin : x ∈ Set.Ioc (-1:ℝ) 15 := by simpa using hx.2
    have hx' : v23814Representative (x : V23814Circle) ∈ T := hx.1
    rwa [v23814_rep_coe x hwin] at hx'
  have hpre' : v23814Haar (v23814Representative ⁻¹' T) = 0 := by
    rw [hhaar, Measure.smul_apply, smul_eq_mul, hpre, mul_zero]
  exact measure_mono_null (Set.preimage_mono hST) hpre'

/-- Zero extension descends to a.e. equivalence classes. -/
theorem v23821_extend_ae (f g : ℝ → ℂ) (h : f =ᵐ[volume] g) :
    v23814Extend f =ᵐ[v23814Haar] v23814Extend g := by
  have hn : volume {x | ¬ f x = g x} = 0 := by
    simpa only [ae_iff] using h
  have hrep : ∀ᵐ x ∂v23814Haar, f (v23814Representative x) = g (v23814Representative x) := by
    rw [ae_iff]
    exact v23821_rep_null _ hn
  filter_upwards [hrep] with x hx
  simp only [v23814Extend, hx]

/-- Every actual cell mean is invariant under changes on null sets. -/
theorem v23821_cells_ae (L : ℕ) (f g : ℝ → ℂ) (h : f =ᵐ[volume] g) :
    v23820IntervalCells L f = v23820IntervalCells L g := by
  funext j
  unfold v23820IntervalCells v23815CellMean
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h] with x hx _
  exact hx

theorem v23821_cells_bound (L : ℕ) (hL : 0 < L) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    ∀ j, ‖v23820IntervalCells L f j‖ ≤ 1 := by
  obtain ⟨g,_,hg,he⟩ := v23821_bounded_rep f hf hb
  rw [v23821_cells_ae L f g he]
  intro j
  exact v23815_cell_mean_bound L j.val hL g 1 (fun x _ => hg x)

/-- The raw cube convergence holds for arbitrary a.e. unit-bounded real
inputs; all eight Haar marginals ignore null changes. -/
theorem v23821_raw_limit_ae (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @v27RawCube (n+1) ⟨by omega⟩
      (v27IntervalExtend (n+1) (v23820IntervalCells (n+1) f))) atTop
      (𝓝 (v2388Product v23814Haar (fun _ => v23814Extend f))) := by
  obtain ⟨g,hgm,hgb,he⟩ := v23821_bounded_rep f hf hb
  have hseq : (fun n : ℕ => @v27RawCube (n+1) ⟨by omega⟩
      (v27IntervalExtend (n+1) (v23820IntervalCells (n+1) f))) =
      (fun n : ℕ => @v27RawCube (n+1) ⟨by omega⟩
      (v27IntervalExtend (n+1) (v23820IntervalCells (n+1) g))) := by
    funext n; rw [v23821_cells_ae (n+1) f g he]
  rw [hseq, v23813_product_ae v23814Haar _ _ (fun _ => v23821_extend_ae f g he)]
  exact v23820_interval_raw_limit g hgm hgb

/-- The continuous U norm in the manuscript is the raw eighth root,
not the discrete interval-indicator normalized eighth root. -/
theorem v23821_raw_power_ae (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    v2388Product v23814Haar (fun _ => v23814Extend f) =
      (((v23810U v23814Haar (v23814Extend f))^8 : ℝ) : ℂ) := by
  obtain ⟨g,hgm,hgb,he⟩ := v23821_bounded_rep f hf hb
  have he' := v23821_extend_ae f g he
  rw [v23813_product_ae v23814Haar _ _ (fun _ => he'), v23813_U_ae v23814Haar _ _ he']
  apply v23812_cube_power_bounded v23814Haar _ 1 zero_lt_one (v23814_extend_measurable g hgm)
  intro x
  unfold v23814Extend
  split <;> simp_all

/-- The positive limiting denominator is also at most one because the
circle measure is a probability measure and every indicator factor ≤1. -/
theorem v23821_indicator_le_one :
    (v2388Product v23814Haar (fun _ => v23814Extend (fun _ => (1:ℂ)))).re ≤ 1 := by
  have hb : ∀ x, ‖v23814Extend (fun _ => (1:ℂ)) x‖ ≤ 1 := by
    intro x; unfold v23814Extend; split <;> simp
  have hn : ‖v2388Product v23814Haar (fun _ => v23814Extend (fun _ => (1:ℂ)))‖ ≤ 1 := by
    unfold v2388Product
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall (v2388_raw_bound _ (fun _ => hb))
  exact (Complex.re_le_norm _).trans hn

/-- From the exact raw continuous U lower bound, obtain the normalized
discrete ratio bound without assuming it as an extra premise. -/
theorem v23821_ratio_eventual (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hu : δ ≤ v23810U v23814Haar (v23814Extend f)) :
    ∀ᶠ n : ℕ in atTop, δ^8/2 ≤ @v27IntervalCubeRatio (n+1) ⟨by omega⟩
      (v23820IntervalCells (n+1) f) := by
  have hn := Complex.continuous_re.continuousAt.tendsto.comp (v23821_raw_limit_ae f hf hb)
  have hd := Complex.continuous_re.continuousAt.tendsto.comp
    (v23820_interval_raw_limit (fun _ => (1:ℂ)) measurable_const (by simp))
  have ha : δ^8 ≤ (v2388Product v23814Haar (fun _ => v23814Extend f)).re := by
    rw [v23821_raw_power_ae f hf hb, Complex.ofReal_re]
    gcongr <;> positivity
  have hdseq : (fun n : ℕ => (@v27RawCube (n+1) ⟨by omega⟩
      (v27IntervalExtend (n+1) (v23820IntervalCells (n+1) (fun _ => (1:ℂ))))).re) =
      (fun n : ℕ => (@v27RawCube (n+1) ⟨by omega⟩
      (v27IntervalExtend (n+1) (fun _ => 1))).re) := by
    funext n; rw [v23820_indicator_cells (n+1) (by omega)]
  have hd' := hd
  change Tendsto (fun n : ℕ => (@v27RawCube (n+1) ⟨by omega⟩
      (v27IntervalExtend (n+1) (v23820IntervalCells (n+1) (fun _ => (1:ℂ))))).re) atTop _ at hd'
  rw [hdseq] at hd'
  have hr := v23816_ratio_eventual atTop
    (fun n : ℕ => (@v27RawCube (n+1) ⟨by omega⟩
      (v27IntervalExtend (n+1) (v23820IntervalCells (n+1) f))).re)
    (fun n : ℕ => (@v27RawCube (n+1) ⟨by omega⟩
      (v27IntervalExtend (n+1) (fun _ => 1))).re)
    _ _ δ hδ ha v23814_indicator_positive v23821_indicator_le_one
    (by simpa [Function.comp_def] using hn)
    hd'
  simpa only [v27IntervalCubeRatio] using hr

/-- Uniform external input yields the actual discrete witness for an
arbitrary bounded measurable input, at threshold δ/2. The external input
remains a premise and its abstract witness is not a continuous atom. -/
theorem v23821_apply_uniform_inverse (hLSS : V200UniformLSSInput) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧
      ∀ (f : ℝ → ℂ) (δ : ℝ), AEStronglyMeasurable f volume →
      (∀ᵐ x ∂volume, ‖f x‖ ≤ 1) → 0 < δ → δ < 1/2 →
      δ ≤ v23810U v23814Haar (v23814Extend f) →
      ∃ n : ℕ, ∃ w : V51LSSWitness (n+1) (v23820IntervalCells (n+1) f) (δ/2),
        (w.dimension:ℝ) ≤ v200InverseBudget C p (δ/2) ∧
        w.complexity ≤ Real.exp (v200InverseBudget C p (δ/2)) ∧
        w.lipschitzNorm ≤ Real.exp (v200InverseBudget C p (δ/2)) ∧
        w.epsilon⁻¹ ≤ Real.exp (v200InverseBudget C p (δ/2)) ∧
        (∀ x, ‖w.F x‖ ≤ Real.exp (v200InverseBudget C p (δ/2))) := by
  obtain ⟨C,p,hC,hInv⟩ := hLSS
  refine ⟨C,p,hC,?_⟩
  intro f δ hf hb hδ hδ1 hu
  obtain ⟨n,hn⟩ := eventually_atTop.1 (v23821_ratio_eventual f hf hb δ hδ hu)
  letI : NeZero (16*(n+1)) := ⟨by omega⟩
  have hr : (δ/2)^8 ≤ v27IntervalCubeRatio (n+1) (v23820IntervalCells (n+1) f) := by
    calc
      _ ≤ δ^8/2 := by ring_nf; nlinarith [show 0 ≤ δ^8 by positivity]
      _ ≤ _ := hn n le_rfl
  obtain ⟨w,hw⟩ := hInv (n+1) (v23820IntervalCells (n+1) f) (δ/2)
    (by omega) (by linarith) (by linarith) (v23821_cells_bound (n+1) (by omega) f hf hb) hr
  exact ⟨n,w,hw⟩

end
end OpenAI086

#print axioms OpenAI086.v23821_clip_fixed
#print axioms OpenAI086.v23821_bounded_rep
#print axioms OpenAI086.v23821_rep_null
#print axioms OpenAI086.v23821_extend_ae
#print axioms OpenAI086.v23821_cells_ae
#print axioms OpenAI086.v23821_cells_bound
#print axioms OpenAI086.v23821_raw_limit_ae
#print axioms OpenAI086.v23821_raw_power_ae
#print axioms OpenAI086.v23821_indicator_le_one
#print axioms OpenAI086.v23821_ratio_eventual
#print axioms OpenAI086.v23821_apply_uniform_inverse
