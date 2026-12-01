import OpenAI086.PaperProofs.PaperCoreAmplitudePowers
import OpenAI086.PaperProofs.PaperSideMinimum
import OpenAI086.PaperProofs.PaperIntegratedRows

/-! V211: source candidates for the last summations in Proposition 9.3.
The original cell minimum is taken before taking the powers; absolute
errors are not powered. This is not the full localized expansion theorem:
Hölder interpolation, group budgets and the analytic path bound must
still be connected to the configurations of Sections 6–8. -/
namespace OpenAI086
open MeasureTheory

/-- A finite geometric series is bounded independently of its cutoff. -/
theorem v211_geom_bound (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, r^n) ≤ 1/(1-r) := by
  have he (n : ℕ) : (∑ k ∈ Finset.range n, r^k)*(1-r)=1-r^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,add_mul,ih,pow_succ]; ring
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  rw [he]
  linarith [pow_nonneg hr N]

/-- The gap exponents have strictly negative cumulative sums, so each
of the three actual dyadic ratios is in [0,1). -/
theorem v211_amplitude_gap_ratios (p0 θ : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1/4) :
    let p := 1-θ+θ*p0
    let e1 := p-2*(1-θ)
    let e2 := e1
    let e3 := p
    (0 ≤ (2:ℝ)^e1 ∧ (2:ℝ)^e1 < 1) ∧
      (0 ≤ (2:ℝ)^(e1+e2) ∧ (2:ℝ)^(e1+e2) < 1) ∧
      (0 ≤ (2:ℝ)^(e1+e2+e3) ∧ (2:ℝ)^(e1+e2+e3) < 1) := by
  have h := v23_amplitude_exponents p0 θ hp0 hp1 hθ hθ1
  dsimp at h ⊢
  have hpow (x : ℝ) (hx : x < 0) : 0 ≤ (2:ℝ)^x ∧ (2:ℝ)^x < 1 := by
    constructor
    · positivity
    · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      exact mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) hx
  exact ⟨hpow _ h.2.1,hpow _ h.2.2.1,hpow _ h.2.2.2.1⟩

/-- The three gaps are independently summed, with no maximum depth or
amplitude-gap parameter in the resulting bound. -/
theorem v211_three_gap_sum (r₁ r₂ r₃ : ℝ)
    (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₃ : 0 ≤ r₃)
    (h₁' : r₁ < 1) (h₂' : r₂ < 1) (h₃' : r₃ < 1) (N₁ N₂ N₃ : ℕ) :
    (∑ i ∈ Finset.range N₁, ∑ j ∈ Finset.range N₂, ∑ k ∈ Finset.range N₃,
      r₁^i*r₂^j*r₃^k) ≤ (1/(1-r₁))*(1/(1-r₂))*(1/(1-r₃)) := by
  have he : (∑ i ∈ Finset.range N₁, ∑ j ∈ Finset.range N₂, ∑ k ∈ Finset.range N₃,
      r₁^i*r₂^j*r₃^k) =
      (∑ i ∈ Finset.range N₁, r₁^i)*(∑ j ∈ Finset.range N₂, r₂^j)*(∑ k ∈ Finset.range N₃, r₃^k) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [he]
  have hA := v211_geom_bound r₁ h₁ h₁' N₁
  have hB := v211_geom_bound r₂ h₂ h₂' N₂
  have hC := v211_geom_bound r₃ h₃ h₃' N₃
  apply mul_le_mul _ hC (Finset.sum_nonneg fun i _ => pow_nonneg h₃ i) (by positivity)
  exact mul_le_mul hA hB (Finset.sum_nonneg fun i _ => pow_nonneg h₂ i) (by positivity)

/-- Common-bin shift: at most N high bins and a geometric tail below
the core-count threshold. The number of lower bins is unrestricted. -/
theorem v211_common_shift_sum (N K : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∑ _i ∈ Finset.range N, (1:ℝ)) + (∑ i ∈ Finset.range K, r^i) ≤
      (N:ℝ)+1/(1-r) := by
  have h := v211_geom_bound r hr hr1 K
  simpa using add_le_add_left h (N:ℝ)

/-- For nonnegative terms the cell minimum is subadditive. This gives
the same powered gain as subadditivity of t^p, without any fractional
power being applied to the absolute error. -/
theorem v211_min_add (η a b : ℝ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min η (a+b) ≤ min η a+min η b := by
  by_cases hA : a ≤ η
  · by_cases hB : b ≤ η
    · rw [min_eq_right hA,min_eq_right hB]
      exact min_le_right _ _
    · rw [min_eq_right hA,min_eq_left (le_of_not_ge hB)]
      exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge hA)]
    exact (min_le_left _ _).trans (by linarith [le_min hη hb : 0 ≤ min η b])

theorem v211_min_finite_sum {I : Type*} (S : Finset I) (a : I → ℝ)
    (η : ℝ) (hη : 0 ≤ η) (ha : ∀ i ∈ S, 0 ≤ a i) :
    min η (∑ i ∈ S, a i) ≤ ∑ i ∈ S, min η (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [min_eq_right hη]
  | @insert i S hi ih =>
    have hi0 := ha i (Finset.mem_insert_self _ _)
    have hS0 : ∀ j ∈ S, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (v211_min_add η (a i) _ hη hi0 (Finset.sum_nonneg hS0)).trans
      (add_le_add_left (ih hS0) _)

theorem v211_cell_powered {I : Type*} (S : Finset I) (a : I → ℝ)
    (η p err : ℝ) (hη : 0 < η) (hp : 0 < p) (hp1 : p ≤ 1)
    (ha : ∀ i ∈ S, 0 ≤ a i) (he : 0 ≤ err) :
    min η ((∑ i ∈ S, a i)+err) ≤ η^(1-p)*(∑ i ∈ S, (a i)^p)+err := by
  apply (v24_min_add_error η _ err he).trans
  apply add_le_add_right
  apply (v211_min_finite_sum S a η hη.le ha).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => v24_min_power η (a i) p hη (ha i hi) hp hp1

/-- Convert a bound for the actual weighted powered principal terms
and the absolute errors to the conclusion of Proposition 9.3. -/
theorem v211_weighted_core_bound {Cell Config : Type*} (cells : Finset Cell)
    (configs : Cell → Finset Config) (w err : Cell → ℝ) (a : Cell → Config → ℝ)
    (η p K E : ℝ) (hη : 0 < η) (hp : 0 < p) (hp1 : p ≤ 1)
    (hw : ∀ i ∈ cells, 0 ≤ w i) (he : ∀ i ∈ cells, 0 ≤ err i)
    (ha : ∀ i ∈ cells, ∀ c ∈ configs i, 0 ≤ a i c)
    (hcore : (∑ i ∈ cells, w i*(∑ c ∈ configs i, (a i c)^p)) ≤ K)
    (herr : (∑ i ∈ cells, w i*err i) ≤ E) :
    (∑ i ∈ cells, w i*min η ((∑ c ∈ configs i, a i c)+err i)) ≤ η^(1-p)*K+E := by
  calc
    _ ≤ ∑ i ∈ cells, w i*(η^(1-p)*(∑ c ∈ configs i, (a i c)^p)+err i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (v211_cell_powered (configs i) (a i) η p (err i) hη hp hp1 (ha i hi) (he i hi)) (hw i hi)
    _ = η^(1-p)*(∑ i ∈ cells, w i*(∑ c ∈ configs i, (a i c)^p)) + ∑ i ∈ cells, w i*err i := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcore (by positivity)) herr

/-- Exact path integration for a finite set of real spatial cells.
The measure may be restricted to the current attempt root. Unlike a
finite proxy model this identity uses the actual measure of every cell. -/
theorem v211_path_integral {Ω Cell : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cells : Finset Cell) (J : Cell → Set Ω) (F : Cell → ℝ)
    (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (hi : ∀ i ∈ cells, Integrable ((J i).indicator (fun _ : Ω => F i)) μ) :
    (∫ x, ∑ i ∈ cells, (J i).indicator (fun _ : Ω => F i) x ∂μ) =
      ∑ i ∈ cells, (μ (J i)).toReal*F i := by
  classical
  rw [integral_finset_sum _ hi]
  apply Finset.sum_congr rfl
  intro i hmem
  rw [integral_indicator (hm i hmem)]
  simp [MeasureTheory.integral_const, Measure.real, smul_eq_mul, mul_comm]

/-- Integrate the actual pointwise powered budget. The integral is over
 the current root when μ is its restricted Lebesgue measure. -/
theorem v211_integrated_core_budget {Ω Cell : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cells : Finset Cell)
    (J : Cell → Set Ω) (F : Cell → ℝ) (K : ℝ)
    (hm : ∀ i ∈ cells, MeasurableSet (J i))
    (hi : ∀ i ∈ cells, Integrable ((J i).indicator (fun _ : Ω => F i)) μ)
    (hpath : ∀ᵐ x ∂μ, (∑ i ∈ cells, (J i).indicator (fun _ : Ω => F i) x) ≤ K) :
    (∑ i ∈ cells, (μ (J i)).toReal*F i) ≤ K*(μ Set.univ).toReal := by
  rw [← v211_path_integral μ cells J F hm hi]
  have hs : Integrable (fun x => ∑ i ∈ cells, (J i).indicator (fun _ : Ω => F i) x) μ :=
    integrable_finset_sum _ hi
  have h := integral_mono_ae hs (integrable_const K) hpath
  simpa [MeasureTheory.integral_const,Measure.real,smul_eq_mul,mul_comm] using h

end OpenAI086
