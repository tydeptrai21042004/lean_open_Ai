import OpenAI086.Combined.SideBounds
import OpenAI086.Finite.FiniteRowCauchySchwarz
import OpenAI086.PaperProofs.PaperCoreSummation

/-! Manuscript Sections 7.4 and 9.5 (pp.59, 89–90): the group sum is
estimated before the fractional power and the original cell minimum.
Actual spatial measure is used. Construction of the localized factors,
certified endpoint budgets and sparse-count estimates remains open.
All proof bodies are uncompiled candidates. -/
noncomputable section
namespace OpenAI086
open MeasureTheory Set

/-- Group-aggregated size, including the zero-energy case. -/
def v23831GroupSize {G : Type*} [Fintype G] (a : G → ℝ) : ℝ :=
  Real.sqrt (∑ g, (a g)^2)

theorem v23831_group_size_sq {G : Type*} [Fintype G] (a : G → ℝ) :
    (v23831GroupSize a)^2 = ∑ g, (a g)^2 := by
  unfold v23831GroupSize
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem v23831_group_size_point {G : Type*} [Fintype G] (a : G → ℝ) (g : G) :
    a g ≤ v23831GroupSize a := by
  classical
  have h : (a g)^2 ≤ ∑ j, (a j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ g)
  rw [← v23831_group_size_sq a] at h
  have hn : 0 ≤ v23831GroupSize a := Real.sqrt_nonneg _
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) (show 0 < a g + v23831GroupSize a by linarith)]

/-- Actual group Cauchy--Schwarz; no factor depending on the group count. -/
theorem v23831_group_pair {G : Type*} [Fintype G] (a b : G → ℝ) :
    (∑ g, a g*b g) ≤ v23831GroupSize a*v23831GroupSize b := by
  have h := finite_row_cauchy_schwarz a b
  rw [← v23831_group_size_sq a, ← v23831_group_size_sq b, ← mul_pow] at h
  have hn : 0 ≤ v23831GroupSize a*v23831GroupSize b :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad)
    (show 0 < (∑ g, a g*b g)+v23831GroupSize a*v23831GroupSize b by linarith)]

/-- Sum the actual complex group terms before taking any power. `c` is a
shared third size or the aggregate of group-indexed third sizes. `D`
includes the bounded fourth factor and the local form constant. -/
theorem v23831_group_three {G : Type*} [Fintype G]
    (z : G → ℂ) (a b : G → ℝ) (c D : ℝ)
    (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hz : ∀ g, ‖z g‖ ≤ D*c*(a g*b g)) :
    ‖∑ g, z g‖ ≤ D*(v23831GroupSize a*v23831GroupSize b*c) := by
  calc
    _ ≤ ∑ g, ‖z g‖ := norm_sum_le _ _
    _ ≤ ∑ g, D*c*(a g*b g) := Finset.sum_le_sum fun g _ => hz g
    _ = D*c*(∑ g, a g*b g) := by rw [Finset.mul_sum]
    _ ≤ D*c*(v23831GroupSize a*v23831GroupSize b) :=
      mul_le_mul_of_nonneg_left (v23831_group_pair a b) (mul_nonneg hD hc)
    _ = _ := by ring

/-- The group-indexed third side is bounded by its aggregate without
introducing a separate multiplicity factor. -/
theorem v23831_group_three_indexed {G : Type*} [Fintype G]
    (z : G → ℂ) (a b c : G → ℝ) (D : ℝ)
    (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) (hc : ∀ g, 0 ≤ c g)
    (hD : 0 ≤ D) (hz : ∀ g, ‖z g‖ ≤ D*c g*(a g*b g)) :
    ‖∑ g, z g‖ ≤ D*(v23831GroupSize a*v23831GroupSize b*v23831GroupSize c) := by
  apply v23831_group_three z a b (v23831GroupSize c) D ha hb (Real.sqrt_nonneg _) hD
  intro g
  exact (hz g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (v23831_group_size_point c g) hD)
    (mul_nonneg (ha g) (hb g)))

/-- A large frozen complement is charged to its squared difference, not
as a new independent group or as a uniform bounded complement. -/
theorem v23831_frozen_flag {X : Type*} [NormedAddCommGroup X]
    (current frozen : X) (C : ℝ) (hC : 0 < C) (hcur : ‖current‖ ≤ C) :
    (if 2*C < ‖frozen‖ then (1:ℝ) else 0) ≤ ‖frozen-current‖^2/C^2 := by
  have htri : ‖frozen‖ ≤ ‖frozen-current‖+‖current‖ := by
    calc
      ‖frozen‖ = ‖frozen-current+current‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  split_ifs with h
  · apply (le_div_iff₀ (sq_pos_of_pos hC)).mpr
    have hd : C < ‖frozen-current‖ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hd.le) (show 0 ≤ ‖frozen-current‖+C by positivity)]
  · positivity

/-- Finite measurable spatial cells: integrate a path cap without an
additional integrability premise for the constant-on-cell data. -/
theorem v23831_integrate_path_cap {Ω Cell : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (F : Cell → ℝ) (K : ℝ)
    (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (hpath : ∀ᵐ x ∂μ, (∑ i ∈ cells, (J i).indicator (fun _ : Ω => F i) x) ≤ K) :
    (∑ i ∈ cells, (μ (J i)).toReal*F i) ≤ K*(μ univ).toReal := by
  exact v211_integrated_core_budget μ cells J F K hm
    (fun i hi => (integrable_const (F i)).indicator (hm i hi)) hpath

/-- Convert indicator sums to the actual subset of cells containing x. -/
theorem v23831_path_filter {Ω Cell : Type*} (cells : Finset Cell)
    (J : Cell → Set Ω) (F : Cell → ℝ) (x : Ω)
    [DecidablePred (fun i : Cell => x ∈ J i)] :
    (∑ i ∈ cells, (J i).indicator (fun _ : Ω => F i) x) =
      ∑ i ∈ cells.filter (fun i => x ∈ J i), F i := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x ∈ J i <;> simp [h]

/-- Actual spatial three-side bound from a.e. pathwise square caps. The
constant 3 is harmless for the polynomial cost; the group count and tree
depth do not appear. Here a,b,c are the aggregated sizes, not individual
terms. The fourth bounded factor has already been taken outside. -/
theorem v23831_three_side_spatial {Ω Cell : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (a b c : Cell → ℝ) (A B C p : ℝ)
    (hp : 2/3 ≤ p) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (ha : ∀ i ∈ cells, 0 ≤ a i) (hb : ∀ i ∈ cells, 0 ≤ b i) (hc : ∀ i ∈ cells, 0 ≤ c i)
    (hpath : ∀ᵐ x ∂μ,
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => (a i)^2) x) ≤ A^2 ∧
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => (b i)^2) x) ≤ B^2 ∧
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => (c i)^2) x) ≤ C^2) :
    (∑ i ∈ cells, (μ (J i)).toReal*(a i*b i*c i)^p) ≤
      3*(A*B*C)^p*(μ univ).toReal := by
  classical
  apply v23831_integrate_path_cap μ cells J (fun i => (a i*b i*c i)^p) _ hm
  filter_upwards [hpath] with x hx
  simp only [v23831_path_filter] at hx ⊢
  exact v39_three_side_scaled_budget (cells.filter (fun i => x ∈ J i)) a b c A B C p hp hA hB hC
    (fun i hi => ha i (Finset.mem_filter.mp hi).1)
    (fun i hi => hb i (Finset.mem_filter.mp hi).1)
    (fun i hi => hc i (Finset.mem_filter.mp hi).1) hx.1 hx.2.1 hx.2.2

/-- Group summation followed by the actual spatial powered estimate.
In particular no separate cell minimum or power is applied to groups. -/
theorem v23831_group_spatial_power {Ω Cell G : Type*} [MeasurableSpace Ω] [Fintype G]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (z : Cell → G → ℂ) (a b c : Cell → G → ℝ)
    (A B C D p : ℝ) (hp : 2/3 ≤ p) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 ≤ D) (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (ha : ∀ i ∈ cells, ∀ g, 0 ≤ a i g) (hb : ∀ i ∈ cells, ∀ g, 0 ≤ b i g)
    (hc : ∀ i ∈ cells, ∀ g, 0 ≤ c i g)
    (hz : ∀ i ∈ cells, ∀ g, ‖z i g‖ ≤ D*c i g*(a i g*b i g))
    (hpath : ∀ᵐ x ∂μ,
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => ∑ g, (a i g)^2) x) ≤ A^2 ∧
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => ∑ g, (b i g)^2) x) ≤ B^2 ∧
      (∑ i ∈ cells, (J i).indicator (fun _ : Ω => ∑ g, (c i g)^2) x) ≤ C^2) :
    (∑ i ∈ cells, (μ (J i)).toReal*‖∑ g, z i g‖^p) ≤
      D^p*(3*(A*B*C)^p*(μ univ).toReal) := by
  have hcap := v23831_three_side_spatial μ cells J
    (fun i => v23831GroupSize (a i)) (fun i => v23831GroupSize (b i))
    (fun i => v23831GroupSize (c i)) A B C p hp hA hB hC hm
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ _ => Real.sqrt_nonneg _) (by simpa only [v23831_group_size_sq] using hpath)
  calc
    _ ≤ ∑ i ∈ cells, (μ (J i)).toReal*
        (D*(v23831GroupSize (a i)*v23831GroupSize (b i)*v23831GroupSize (c i)))^p := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
        (v23831_group_three_indexed (z i) (a i) (b i) (c i) D
          (ha i hi) (hb i hi) (hc i hi) hD (hz i hi)) (by linarith)) ENNReal.toReal_nonneg
    _ = D^p*(∑ i ∈ cells, (μ (J i)).toReal*
        (v23831GroupSize (a i)*v23831GroupSize (b i)*v23831GroupSize (c i))^p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.mul_rpow hD (by unfold v23831GroupSize; positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcap (Real.rpow_nonneg hD _)

/-- Proposition 9.3 last step: take the minimum of the actual complex
cell total, only then split into powered principal configurations and
absolute errors. The powered path cap is still an explicit hypothesis. -/
theorem v23831_core_spatial_min {Ω Cell Config : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (configs : Cell → Finset Config)
    (z : Cell → ℂ) (a : Cell → Config → ℝ) (err : Cell → ℝ)
    (η p K E : ℝ) (hη : 0 < η) (hp : 0 < p) (hp1 : p ≤ 1)
    (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (he : ∀ i ∈ cells, 0 ≤ err i)
    (ha : ∀ i ∈ cells, ∀ c ∈ configs i, 0 ≤ a i c)
    (hz : ∀ i ∈ cells, ‖z i‖ ≤ (∑ c ∈ configs i, a i c)+err i)
    (hpath : ∀ᵐ x ∂μ, (∑ i ∈ cells, (J i).indicator
      (fun _ : Ω => ∑ c ∈ configs i, (a i c)^p) x) ≤ K)
    (herr : (∑ i ∈ cells, (μ (J i)).toReal*err i) ≤ E*(μ univ).toReal) :
    (∑ i ∈ cells, (μ (J i)).toReal*min η ‖z i‖) ≤
      (η^(1-p)*K+E)*(μ univ).toReal := by
  have hcore := v23831_integrate_path_cap μ cells J
    (fun i => ∑ c ∈ configs i, (a i c)^p) K hm hpath
  calc
    _ ≤ ∑ i ∈ cells, (μ (J i)).toReal*min η ((∑ c ∈ configs i, a i c)+err i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (min_le_min (le_refl η) (hz i hi)) ENNReal.toReal_nonneg
    _ ≤ η^(1-p)*(K*(μ univ).toReal)+E*(μ univ).toReal :=
      v211_weighted_core_bound cells configs (fun i => (μ (J i)).toReal) err a η p _ _
        hη hp hp1 (fun _ _ => ENNReal.toReal_nonneg) he ha hcore herr
    _ = _ := by ring

#print axioms v23831_group_size_sq
#print axioms v23831_group_size_point
#print axioms v23831_group_pair
#print axioms v23831_group_three
#print axioms v23831_group_three_indexed
#print axioms v23831_frozen_flag
#print axioms v23831_integrate_path_cap
#print axioms v23831_path_filter
#print axioms v23831_three_side_spatial
#print axioms v23831_group_spatial_power
#print axioms v23831_core_spatial_min
end OpenAI086
