import OpenAI086.PaperProofs.PaperCubeDensityTransfer

/-! V238.20. Candidate proof of the bounded-density obligation in V238.19,
using Mathlib continuous approximation on regular measures. The interval
identification and ratio limit use the actual cyclic cube definition. -/
namespace OpenAI086
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators
noncomputable section
local instance : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

/-- Radial clipping is continuous, even at the origin and the unit circle. -/
def v23820Clip (z : ℂ) : ℂ := (max (1:ℝ) ‖z‖)⁻¹ • z

theorem v23820_clip_continuous : Continuous v23820Clip := by
  have h : Continuous (fun z : ℂ => max (1:ℝ) ‖z‖) := continuous_const.max continuous_norm
  exact (h.inv₀ (fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).smul continuous_id

theorem v23820_clip_bound (z : ℂ) : ‖v23820Clip z‖ ≤ 1 := by
  have hp : 0 < max (1:ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [v23820Clip, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul]
  exact (div_le_iff₀ hp).mpr (by simpa using le_max_right (1:ℝ) ‖z‖)

theorem v23820_clip_error (w z : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖w-v23820Clip z‖ ≤ 2*‖w-z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · simp only [v23820Clip, max_eq_left hz, inv_one, one_smul]
    linarith [norm_nonneg (w-z)]
  · have hp : 0 < ‖z‖ := lt_trans zero_lt_one (lt_of_not_ge hz)
    have he : ‖z-v23820Clip z‖ = ‖z‖-1 := by
      rw [v23820Clip, max_eq_right (le_of_lt (lt_of_not_ge hz))]
      have heq : z - ‖z‖⁻¹ • z = (1-‖z‖⁻¹) • z := by rw [sub_smul, one_smul]
      have hi : ‖z‖⁻¹ ≤ 1 := (inv_le_one₀ hp).mpr (le_of_lt (lt_of_not_ge hz))
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi)]
      field_simp <;> ring
    have hb : ‖z‖-1 ≤ ‖w-z‖ := by
      have h := norm_sub_norm_le z w
      rw [norm_sub_rev z w] at h
      linarith
    calc
      ‖w-v23820Clip z‖ = ‖(w-z)+(z-v23820Clip z)‖ := by congr 1 <;> abel
      _ ≤ ‖w-z‖+‖z-v23820Clip z‖ := norm_add_le _ _
      _ ≤ 2*‖w-z‖ := by rw [he]; linarith

/-- All bounded measurable real lifts are integrable on each finite interval. -/
theorem v23820_interval_of_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : ℝ → E) (hf : Measurable f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  constructor <;> apply IntegrableOn.of_bound (by simp) hf.aestronglyMeasurable B <;>
    exact Eventually.of_forall hb

theorem v23820_unit_memLp (f : V23814Circle → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) : MemLp f 2 v23814Haar :=
  MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb)

theorem v23820_unit_L2 (f : V23814Circle → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) : v23813L2 v23814Haar f ≤ 1 := by
  have h : eLpNorm f 2 v23814Haar ≤ 1 := by
    simpa using (eLpNorm_le_of_ae_bound (p:=2) (μ:=v23814Haar)
      hf.aestronglyMeasurable (Eventually.of_forall hb))
  unfold v23813L2
  simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ⊤) h

/-- Probability Haar L¹ is exactly the normalized real period integral. -/
theorem v23820_L1_period (f : V23814Circle → ℂ) (hf : Measurable f) :
    (eLpNorm f 1 v23814Haar).toReal =
      (1/16:ℝ) * ∫ x in (0:ℝ)..16, ‖f (x:V23814Circle)‖ := by
  rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hf.aestronglyMeasurable,
    v23814Haar, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (16:ℝ) 0 (fun x => ‖f x‖)]
  simp [one_div, smul_eq_mul]

/-- Bounded continuous density, with no assumed density premise. -/
theorem v23820_bounded_density (f : V23814Circle → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) : V23819BoundedDensity f := by
  intro ε hε
  have hf2 := v23820_unit_memLp f hf hb
  obtain ⟨b,hbapprox,hbmem⟩ := hf2.exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (ε:=ENNReal.ofReal (ε/2)) (by positivity)
  let g : V23814Circle → ℂ := v23820Clip ∘ b
  have hgc : Continuous g := v23820_clip_continuous.comp b.continuous
  have hg1 : ∀ x, ‖g x‖ ≤ 1 := fun x => v23820_clip_bound (b x)
  have hg2 := v23820_unit_memLp g hgc.measurable hg1
  have hdm : Measurable (fun x => f x-g x) := hf.sub hgc.measurable
  have hsmall : eLpNorm (fun x => f x-g x) 2 v23814Haar ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ eLpNorm ((2:ℝ) • (f - (b : V23814Circle → ℂ))) 2 v23814Haar := by
        apply eLpNorm_mono hdm.aestronglyMeasurable
        intro x
        simpa [Pi.smul_apply, norm_smul, Real.norm_eq_abs, g, Function.comp_def] using
          v23820_clip_error (f x) (b x) (hb x)
      _ = ‖(2:ℝ)‖ₑ * eLpNorm (f - (b : V23814Circle → ℂ)) 2 v23814Haar :=
        eLpNorm_const_smul _ _ _ _
      _ ≤ ‖(2:ℝ)‖ₑ * ENNReal.ofReal (ε/2) := _root_.mul_le_mul_right hbapprox _
      _ = ENNReal.ofReal ε := by
        rw [show ‖(2:ℝ)‖ₑ = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1 <;> ring
  have hd2 : v23813L2 v23814Haar (fun x => f x-g x) ≤ ε := by
    unfold v23813L2
    simpa [ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall
  refine ⟨g,hgc,hg1,hg2,v23820_unit_L2 g hgc.measurable hg1,hd2,?_,?_⟩
  · intro a b'
    apply v23820_interval_of_bound _ (hdm.norm.comp (AddCircle.continuous_mk' (16:ℝ)).measurable) 2
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by linarith [hb (x:V23814Circle),hg1 (x:V23814Circle)])
  · rw [← v23820_L1_period (fun x => f x-g x) hdm]
    have h1 : eLpNorm (fun x => f x-g x) 1 v23814Haar ≤ ENNReal.ofReal ε :=
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans hsmall
    simpa [ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h1

/-- Actual measurable circle cell-average convergence. -/
theorem v23820_measurable_cell_limit (f : V23814Circle → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @v27RawCube (n+1) ⟨by omega⟩ (v23818Cells (n+1) f)) atTop
      (𝓝 (v2388Product v23814Haar (fun _ => f))) := by
  apply v23819_cell_limit_of_density f _ hb (v23820_unit_memLp f hf hb)
    (v23820_unit_L2 f hf hb) (v23820_bounded_density f hf hb)
  intro a b
  exact v23820_interval_of_bound _ (hf.comp (AddCircle.continuous_mk' (16:ℝ)).measurable)
    1 (fun x => hb _) a b

/-- Periodic lift agrees with interval zero extension throughout the open
fundamental interval. The omitted endpoints have measure zero. -/
theorem v23820_extend_period (f : ℝ → ℂ) (x : ℝ) (hx : 0 < x ∧ x < 16) :
    v23814Extend f (x : V23814Circle) = if x ∈ Set.Ico (0:ℝ) 1 then f x else 0 := by
  by_cases h : x ≤ 15
  · exact v23814_extend_coe f x ⟨by linarith [hx.1],h⟩
  · have he : ((x-16:ℝ):V23814Circle) = (x:V23814Circle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [← he, v23814_extend_coe f (x-16) ⟨by linarith,by linarith [hx.2]⟩]
    have hleft : x-16 ∉ Set.Ico (0:ℝ) 1 := fun ht => by linarith [ht.1,hx.2]
    have hright : x ∉ Set.Ico (0:ℝ) 1 := fun ht => by linarith [ht.2]
    simp [hleft,hright]

def v23820IntervalCells (L : ℕ) (f : ℝ → ℂ) (j : Fin L) : ℂ :=
  v23815CellMean L f j.val

/-- Equality of the full-circle cell averages and the actual cyclic zero
extension of the first L cell averages. No wraparound cell is discarded. -/
theorem v23820_interval_cells (L : ℕ) [NeZero (16*L)] (hL : 0 < L) (f : ℝ → ℂ) :
    v23818Cells L (v23814Extend f) = v27IntervalExtend L (v23820IntervalCells L f) := by
  funext j
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have hj : j.val < 16*L := ZMod.val_lt j
  have hab : (j.val:ℝ)/L ≤ ((j.val+1:ℕ):ℝ)/L :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.val) hp.le
  have hbounds : ∀ x ∈ Set.Ioo ((j.val:ℝ)/L) (((j.val+1:ℕ):ℝ)/L), 0 < x ∧ x < 16 := by
    intro x hx
    constructor
    · exact (div_nonneg (Nat.cast_nonneg _) hp.le).trans_lt hx.1
    · apply hx.2.trans_le
      apply (div_le_iff₀ hp).mpr
      exact_mod_cast (show j.val+1 ≤ 16*L by omega)
  by_cases h : j.val < L
  · simp only [v27IntervalExtend, dif_pos h, v23818Cells, v23820IntervalCells, v23815CellMean]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro x hx
    rw [v23820_extend_period f x (hbounds x hx)]
    have hu : ((j.val+1:ℕ):ℝ)/L ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using (show (j.val+1:ℝ) ≤ L by exact_mod_cast (show j.val+1 ≤ L by omega)))
    simp [show x ∈ Set.Ico (0:ℝ) 1 from ⟨(hbounds x hx).1.le,hx.2.trans_le hu⟩]
  · rw [v27IntervalExtend, dif_neg h, v23818Cells, v23815CellMean]
    have hi : (∫ x in (j.val:ℝ)/L..((j.val+1:ℕ):ℝ)/L, v23814Extend f (x:V23814Circle)) = 0 := by
      calc
        _ = ∫ x in (j.val:ℝ)/L..((j.val+1:ℕ):ℝ)/L, (0:ℂ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hab
          intro x hx
          rw [v23820_extend_period f x (hbounds x hx)]
          have hl : 1 ≤ (j.val:ℝ)/L := (le_div_iff₀ hp).mpr
            (by simpa using (show (L:ℝ) ≤ j.val by exact_mod_cast (Nat.le_of_not_gt h)))
          simp [show x ∉ Set.Ico (0:ℝ) 1 from fun ht => by linarith [ht.2,hx.1]]
        _ = 0 := by simp
    rw [hi,smul_zero]

/-- Actual interval numerator convergence, without a density premise. -/
theorem v23820_interval_raw_limit (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @v27RawCube (n+1) ⟨by omega⟩
      (v27IntervalExtend (n+1) (v23820IntervalCells (n+1) f))) atTop
      (𝓝 (v2388Product v23814Haar (fun _ => v23814Extend f))) := by
  have he : ∀ x, ‖v23814Extend f x‖ ≤ 1 := by
    intro x
    unfold v23814Extend
    split <;> simp_all
  convert v23820_measurable_cell_limit (v23814Extend f) (v23814_extend_measurable f hf) he using 1
  funext n
  letI : NeZero (16*(n+1)) := ⟨by omega⟩
  rw [v23820_interval_cells (n+1) (by omega) f]

/-- The normalizing interval indicator uses exact constant cell averages. -/
theorem v23820_indicator_cells (L : ℕ) (hL : 0 < L) :
    v23820IntervalCells L (fun _ => (1:ℂ)) = fun _ => 1 := by
  funext j
  exact v23815_cell_mean_const L j.val hL 1

/-- Convergence of the actual normalized discrete interval cube ratio. -/
theorem v23820_interval_ratio_limit (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @v27IntervalCubeRatio (n+1) ⟨by omega⟩
      (v23820IntervalCells (n+1) f)) atTop
      (𝓝 ((v2388Product v23814Haar (fun _ => v23814Extend f)).re /
        (v2388Product v23814Haar (fun _ => v23814Extend (fun _ => (1:ℂ)))).re)) := by
  have hn := Complex.continuous_re.continuousAt.tendsto.comp (v23820_interval_raw_limit f hf hb)
  have hd := Complex.continuous_re.continuousAt.tendsto.comp
    (v23820_interval_raw_limit (fun _ => (1:ℂ)) measurable_const (by simp))
  have hr := hn.div hd v23814_indicator_positive.ne'
  convert hr using 1
  funext n
  simp [Function.comp_def, v27IntervalCubeRatio, v23820_indicator_cells (n+1) (by omega)]

/-- The limiting interval ratio supplies an eventual quantitative lower
bound, with the exact manuscript numerator and denominator. -/
theorem v23820_interval_ratio_eventual (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hlarge : δ^8 ≤ (v2388Product v23814Haar (fun _ => v23814Extend f)).re /
      (v2388Product v23814Haar (fun _ => v23814Extend (fun _ => (1:ℂ)))).re) :
    ∀ᶠ n : ℕ in atTop, δ^8/2 ≤ @v27IntervalCubeRatio (n+1) ⟨by omega⟩
      (v23820IntervalCells (n+1) f) := by
  have hr := v23820_interval_ratio_limit f hf hb
  have hs : δ^8/2 < (v2388Product v23814Haar (fun _ => v23814Extend f)).re /
      (v2388Product v23814Haar (fun _ => v23814Extend (fun _ => (1:ℂ)))).re := by
    nlinarith [show 0 < δ^8 by positivity]
  filter_upwards [(tendsto_order.mp hr).1 _ hs] with n hn
  exact hn.le

end
end OpenAI086

#print axioms OpenAI086.v23820_clip_continuous
#print axioms OpenAI086.v23820_clip_bound
#print axioms OpenAI086.v23820_clip_error
#print axioms OpenAI086.v23820_interval_of_bound
#print axioms OpenAI086.v23820_unit_memLp
#print axioms OpenAI086.v23820_unit_L2
#print axioms OpenAI086.v23820_L1_period
#print axioms OpenAI086.v23820_bounded_density
#print axioms OpenAI086.v23820_measurable_cell_limit
#print axioms OpenAI086.v23820_extend_period
#print axioms OpenAI086.v23820_interval_cells
#print axioms OpenAI086.v23820_interval_raw_limit
#print axioms OpenAI086.v23820_indicator_cells
#print axioms OpenAI086.v23820_interval_ratio_limit

#print axioms OpenAI086.v23820_interval_ratio_eventual
