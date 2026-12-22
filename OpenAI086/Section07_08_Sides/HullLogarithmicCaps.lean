import OpenAI086.Section07_08_Sides.HullFirstCrossing

/-! Section 7.6, p.61. A dyadic layer argument for the truncated maximal
integral, followed by the actual common first-crossing charge.
Proof candidates; no kernel execution is claimed. -/
noncomputable section
namespace OpenAI086
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {Ω Cell G : Type*} [MeasurableSpace Ω]

/-- A finite hull maximum is measurable on entire hull cells. -/
theorem v23834_max_measurable (S : Finset Cell) (J : Cell → Set Ω)
    (a : Cell → ℝ≥0) (hm : ∀ i, MeasurableSet (J i)) :
    Measurable (v23833Max S J a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [v23833Max] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ≥0)))
  | @insert i S hi ih =>
    have he : v23833Max (insert i S) J a = fun x =>
        if x ∈ J i then max (a i) (v23833Max S J a x) else v23833Max S J a x := by
      funext x
      by_cases hx : x ∈ J i <;> simp [v23833Max, Finset.filter_insert, hx, Finset.sup_insert]
    rw [he]
    exact Measurable.ite (hm i) (measurable_const.max ih) ih

/-- One dyadic layer has height at most its lower endpoint. -/
theorem v23834_double_point (t z : ℝ≥0∞) :
    min (2*t) z ≤ min t z + (if t < z then t else 0) := by
  by_cases h : t < z
  · simp only [if_pos h, min_eq_left h.le]
    rw [← two_mul]
    exact min_le_left _ _
  · have hz : z ≤ t := le_of_not_gt h
    simpa [if_neg h, min_eq_right hz] using (min_le_right (2*t) z)

/-- The lower layer is supported on the positive set. -/
theorem v23834_base_point (t z : ℝ≥0∞) :
    min t z ≤ if 0 < z then t else 0 := by
  by_cases h : 0 < z
  · simpa [h] using (min_le_left t z)
  · have hz : z = 0 := le_antisymm (le_of_not_gt h) bot_le
    simp [hz]

/-- Integrate the constant on a superlevel set, with no infinity subtraction. -/
theorem v23834_level_integral (μ : Measure Ω) (m : Ω → ℝ≥0∞)
    (hm : Measurable m) (s t : ℝ≥0∞) :
    (∫⁻ x, (if s < m x then t else 0) ∂μ) = t * μ {x | s < m x} := by
  classical
  have hs : MeasurableSet {x | s < m x} := measurableSet_lt measurable_const hm
  have he : (fun x => if s < m x then t else 0) =
      {x | s < m x}.indicator (fun _ => t) := by
    funext x; by_cases hx : s < m x <;> simp [hx, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [he, lintegral_indicator hs]
  simp [lintegral_const, Measure.restrict_apply_univ]

/-- A truncated integral over a finite family of measurable maxima. -/
def v23834Trunc [Fintype G] (μ : Measure Ω) (m : G → Ω → ℝ≥0∞)
    (t : ℝ≥0∞) : ℝ≥0∞ := ∑ g, ∫⁻ x, min t (m g x) ∂μ

/-- Weak L1 charges each successive dyadic layer by E, not by the
number of groups. The base layer uses the total support measure. -/
theorem v23834_dyadic_trunc [Fintype G] (μ : Measure Ω)
    (m : G → Ω → ℝ≥0∞) (hm : ∀ g, Measurable (m g))
    (b E : ℝ≥0∞) (hb : b ≠ 0) (hbf : b ≠ ⊤)
    (hbase : b * (∑ g, μ {x | 0 < m g x}) ≤ E)
    (hweak : ∀ t : ℝ≥0∞, t ≠ 0 → t ≠ ⊤ →
      t * (∑ g, μ {x | t < m g x}) ≤ E) (n : ℕ) :
    v23834Trunc μ m (2^n*b) ≤ (n+1 : ℝ≥0∞)*E := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add]
    calc
      _ ≤ ∑ g, b * μ {x | 0 < m g x} := by
        apply Finset.sum_le_sum
        intro g _
        rw [← v23834_level_integral μ (m g) (hm g) 0 b]
        exact lintegral_mono (fun x => v23834_base_point b (m g x))
      _ ≤ E := by rw [← Finset.mul_sum]; exact hbase
  | succ n ih =>
    let t : ℝ≥0∞ := 2^n*b
    have ht : t ≠ 0 := by dsimp [t]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hb
    have htf : t ≠ ⊤ := by dsimp [t]; exact ENNReal.mul_ne_top (by simp) hbf
    have he : 2^(n+1)*b = 2*t := by dsimp [t]; rw [pow_succ]; ac_rfl
    have hl : ∀ g, (∫⁻ x, min (2*t) (m g x) ∂μ) ≤
        (∫⁻ x, min t (m g x) ∂μ) + t * μ {x | t < m g x} := by
      intro g
      calc
        _ ≤ ∫⁻ x, min t (m g x) + (if t < m g x then t else 0) ∂μ :=
          lintegral_mono (fun x => v23834_double_point t (m g x))
        _ = _ := by
          rw [lintegral_add_left (measurable_const.min (hm g)), v23834_level_integral μ (m g) (hm g)]
    rw [he]
    unfold v23834Trunc at ih ⊢
    calc
      _ ≤ ∑ g, ((∫⁻ x, min t (m g x) ∂μ) + t * μ {x | t < m g x}) :=
        Finset.sum_le_sum (fun g _ => hl g)
      _ = (∑ g, ∫⁻ x, min t (m g x) ∂μ) + t * (∑ g, μ {x | t < m g x}) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (n+1 : ℝ≥0∞)*E + E := add_le_add ih (hweak t ht htf)
      _ = _ := by push_cast; rw [← add_mul]; congr 1 <;> ac_rfl

/-- The logarithmic number of dyadic layers is chosen before any hull
or tree depth enters. -/
theorem v23834_log_horizon (C M : ℝ) (hC : 1 ≤ C) (hM : 1 ≤ M) :
    ∃ n : ℕ, C*M ≤ (2:ℝ)^n ∧
      (n:ℝ)+1 ≤ 2 + Real.log (2+C*M)/Real.log 2 := by
  have hb : 1 ≤ C*M := one_le_mul_of_one_le_of_one_le hC hM
  have hb0 : 0 < C*M := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let n := Nat.ceil (Real.log (C*M)/Real.log 2)
  have hlog : 0 ≤ Real.log (C*M)/Real.log 2 := div_nonneg (Real.log_nonneg hb) h2.le
  refine ⟨n, ?_, ?_⟩
  · apply (Real.log_le_log_iff hb0 (by positivity : 0 < (2:ℝ)^n)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
  · have hn : (n:ℝ) < Real.log (C*M)/Real.log 2+1 := Nat.ceil_lt_add_one hlog
    have hh := div_le_div_of_nonneg_right (Real.log_le_log hb0 (by linarith : C*M ≤ 2+C*M)) h2.le
    linarith

/-- The full hull distribution is bounded by total stack energy, using
actual measured cell averages and the earlier first-crossing weak L1. -/
theorem v23834_hull_distribution [Fintype Cell] [Fintype G]
    (μ : Measure Ω) (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (f : G → Ω → ℝ≥0∞) (t : ℝ≥0) (ht : t ≠ 0)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (havg : ∀ g i, i ∈ S g → (a g i : ℝ≥0∞)*μ (J i) ≤ ∫⁻ x in J i, f g x ∂μ) :
    (t : ℝ≥0∞) * (∑ g, μ {x | t < v23833Max (S g) J (a g) x}) ≤
      ∑ g, ∫⁻ x, f g x ∂μ := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  have h := v23833_full_max_weak μ (S g) J d (a g) (f g) t ht hm hlam (havg g)
  have hh := (ENNReal.le_div_iff_mul_le (by exact_mod_cast ht : (t : ℝ≥0∞) ≠ 0) (by simp)).mp h
  simpa [mul_comm] using hh

/-- Markov's inequality for the sum of the truncated maxima. -/
theorem v23834_joint_markov [Fintype G] (μ : Measure Ω)
    (m : G → Ω → ℝ≥0∞) (hm : ∀ g, Measurable (m g))
    (T U : ℝ≥0∞) (hU : U ≠ 0) (hUf : U ≠ ⊤) :
    μ {x | U < ∑ g, min T (m g x)} ≤ v23834Trunc μ m T / U := by
  classical
  let z := fun x => ∑ g, min T (m g x)
  have hz : Measurable z := by
    unfold z
    first | exact Finset.measurable_sum _ (fun g _ => measurable_const.min (hm g)) | fun_prop | exact?
  apply (ENNReal.le_div_iff_mul_le hU hUf).2
  rw [mul_comm, ← v23834_level_integral μ z hz U U]
  calc
    _ ≤ ∫⁻ x, z x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases h : U < z x
      · simpa [h] using h.le
      · simp [h]
    _ = _ := by unfold z v23834Trunc; rw [lintegral_finsetSum _ (fun g _ => (measurable_const.min (hm g)).aemeasurable)]

/-- The actual hull maximum, viewed as an extended nonnegative function. -/
def v23834Hull (S : G → Finset Cell) (J : Cell → Set Ω) (a : G → Cell → ℝ≥0)
    (g : G) (x : Ω) : ℝ≥0∞ := (v23833Max (S g) J (a g) x : ℝ≥0∞)

theorem v23834_hull_measurable (S : G → Finset Cell) (J : Cell → Set Ω)
    (a : G → Cell → ℝ≥0) (hm : ∀ i, MeasurableSet (J i)) (g : G) :
    Measurable (v23834Hull S J a g) := by
  have h := v23834_max_measurable (S g) J (a g) hm
  unfold v23834Hull
  first | exact ENNReal.measurable_coe.comp h | fun_prop | exact?

/-- Positive maxima are supported on the union of original hull cells. -/
theorem v23834_hull_support (S : G → Finset Cell) (J : Cell → Set Ω)
    (a : G → Cell → ℝ≥0) (g : G) :
    {x | 0 < v23834Hull S J a g x} ⊆ ⋃ i ∈ S g, J i := by
  classical
  intro x hx
  by_contra hn
  have hz : v23833Max (S g) J (a g) x = 0 := by
    apply le_antisymm _ bot_le
    unfold v23833Max
    apply Finset.sup_le
    intro i hi
    have hh := Finset.mem_filter.mp hi
    exact False.elim (hn (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hh.1,hh.2⟩⟩))
  simpa [v23834Hull,hz] using hx

/-- Logarithmic truncation for actual fixed hulls. The support and energy
budgets come from the fixed stack family; no distribution oracle is needed.
Write e=b*M (in the paper choose b=e/M). The logarithmic horizon depends
only on C and M, not on the finite tree or the number of configurations. -/
theorem v23834_hull_log_trunc [Fintype Cell] [Fintype G]
    (μ : Measure Ω) (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (f : G → Ω → ℝ≥0∞)
    (b C M : ℝ≥0) (hb : b ≠ 0) (hC : 1 ≤ C) (hM : 1 ≤ M) (R : ℝ≥0∞)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (havg : ∀ g i, i ∈ S g → (a g i : ℝ≥0∞)*μ (J i) ≤ ∫⁻ x in J i, f g x ∂μ)
    (hsupp : (∑ g, μ (⋃ i ∈ S g, J i)) ≤ (M : ℝ≥0∞)*R)
    (hE : (∑ g, ∫⁻ x, f g x ∂μ) ≤ ((b*M : ℝ≥0) : ℝ≥0∞)*R) :
    v23834Trunc μ (v23834Hull S J a) (↑(C*b*M) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 + Real.log (2+(C:ℝ)*(M:ℝ))/Real.log 2) *
        (((b*M : ℝ≥0) : ℝ≥0∞)*R) := by
  classical
  let m := v23834Hull S J a
  let E : ℝ≥0∞ := ((b*M : ℝ≥0) : ℝ≥0∞)*R
  have hmeas : ∀ g, Measurable (m g) := v23834_hull_measurable S J a hm
  have hbase : (b : ℝ≥0∞)*(∑ g, μ {x | 0 < m g x}) ≤ E := by
    calc
      _ ≤ (b : ℝ≥0∞)*(∑ g, μ (⋃ i ∈ S g, J i)) :=
        _root_.mul_le_mul_right (Finset.sum_le_sum (fun g _ => measure_mono (v23834_hull_support S J a g))) _
      _ ≤ (b : ℝ≥0∞)*((M : ℝ≥0∞)*R) := _root_.mul_le_mul_right hsupp _
      _ = E := by simp [E, mul_assoc]
  have hweak : ∀ t : ℝ≥0∞, t ≠ 0 → t ≠ ⊤ → t*(∑ g, μ {x | t < m g x}) ≤ E := by
    intro t ht htf
    let u := t.toNNReal
    have hu : (u : ℝ≥0∞) = t := ENNReal.coe_toNNReal htf
    have hu0 : u ≠ 0 := by intro h; apply ht; rw [← hu,h]; simp
    rw [← hu]
    exact (by
      simpa [m,v23834Hull] using v23834_hull_distribution μ S J d a f u hu0 hm hlam havg :
      (u : ℝ≥0∞)*(∑ g, μ {x | (u : ℝ≥0∞) < m g x}) ≤ ∑ g, ∫⁻ x, f g x ∂μ).trans hE
  obtain ⟨n,hn,hlog⟩ := v23834_log_horizon C M (by exact_mod_cast hC) (by exact_mod_cast hM)
  have hcap : (↑(C*b*M) : ℝ≥0∞) ≤ 2^n*(b : ℝ≥0∞) := by
    have hh : (C:ℝ)*b*M ≤ (2:ℝ)^n*b := by
      calc
        _ = ((C:ℝ)*M)*b := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hn (show 0 ≤ (b:ℝ) by positivity)
    exact_mod_cast hh
  have hcoeff : (n+1 : ℝ≥0∞) ≤ ENNReal.ofReal (2+Real.log (2+(C:ℝ)*(M:ℝ))/Real.log 2) := by
    have h := ENNReal.ofReal_le_ofReal hlog
    simpa using h
  calc
    _ ≤ v23834Trunc μ m (2^n*(b : ℝ≥0∞)) := by
      apply Finset.sum_le_sum
      intro g _
      exact lintegral_mono (fun x => min_le_min hcap le_rfl)
    _ ≤ (n+1 : ℝ≥0∞)*E := v23834_dyadic_trunc μ m hmeas b E (by exact_mod_cast hb) (by simp) hbase hweak n
    _ ≤ _ := _root_.mul_le_mul_left hcoeff E

/-- The quantitative loss of the common first-crossing family is controlled
by the actual weak L1 energy and the integral of the truncated hulls. -/
theorem v23834_common_cut_bound [Fintype Cell] [Fintype G]
    (μ : Measure Ω) (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (f : G → Ω → ℝ≥0∞) (T U : ℝ≥0)
    (hT : T ≠ 0) (hU : U ≠ 0)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (havg : ∀ g i, i ∈ S g → (a g i : ℝ≥0∞)*μ (J i) ≤ ∫⁻ x in J i, f g x ∂μ) :
    (∑ i ∈ v23833Cuts J d (V23833Bad S J d a T U), μ (J i)) ≤
      (∑ g, ∫⁻ x, f g x ∂μ)/(T : ℝ≥0∞) +
      v23834Trunc μ (v23834Hull S J a) T / (U : ℝ≥0∞) := by
  classical
  let A := fun g => {x | T < v23833Max (S g) J (a g) x}
  let B := {x | U < ∑ g, min T (v23833Max (S g) J (a g) x)}
  have he : {x | (∃ g, T < v23833Max (S g) J (a g) x) ∨
        U < ∑ g, min T (v23833Max (S g) J (a g) x)} = (⋃ g, A g) ∪ B := by
    ext x; simp [A,B]
  have hA : μ (⋃ g, A g) ≤ (∑ g, ∫⁻ x, f g x ∂μ)/(T : ℝ≥0∞) := by
    calc
      _ ≤ ∑ g, μ (A g) := by
        simpa only [tsum_fintype] using measure_iUnion_le A
      _ ≤ _ := (ENNReal.le_div_iff_mul_le (by exact_mod_cast hT) (by simp)).2 (by
        simpa [A,mul_comm] using v23834_hull_distribution μ S J d a f T hT hm hlam havg)
  have hB : μ B ≤ v23834Trunc μ (v23834Hull S J a) T / (U : ℝ≥0∞) := by
    have heB : B = {x | (U : ℝ≥0∞) < ∑ g, min (T : ℝ≥0∞) (v23834Hull S J a g x)} := by
      ext x
      simp only [B,Set.mem_setOf_eq,v23834Hull]
      norm_cast
    rw [heB]
    exact v23834_joint_markov μ _ (v23834_hull_measurable S J a hm) T U (by exact_mod_cast hU) (by simp)
  calc
    _ ≤ μ ((⋃ g, A g) ∪ B) := by rw [← he]; exact v23833_common_cut_charge μ S J d a T U hm hlam
    _ ≤ μ (⋃ g, A g) + μ B := measure_union_le _ _
    _ ≤ _ := add_le_add hA hB

/-- Explicit joint threshold loss: the individual threshold is C times the
energy budget, and the joint threshold can be increased independently.
This combines the actual logarithmic integral and the actual first roots. -/
theorem v23834_common_log_loss [Fintype Cell] [Fintype G]
    (μ : Measure Ω) (S : G → Finset Cell) (J : Cell → Set Ω) (d : Cell → ℕ)
    (a : G → Cell → ℝ≥0) (f : G → Ω → ℝ≥0∞)
    (b C M U : ℝ≥0) (hb : b ≠ 0) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hU : U ≠ 0) (R : ℝ≥0∞)
    (hm : ∀ i, MeasurableSet (J i))
    (hlam : ∀ i j, i ≠ j → ¬ Disjoint (J i) (J j) →
      (d i < d j ∧ J j ⊆ J i) ∨ (d j < d i ∧ J i ⊆ J j))
    (havg : ∀ g i, i ∈ S g → (a g i : ℝ≥0∞)*μ (J i) ≤ ∫⁻ x in J i, f g x ∂μ)
    (hsupp : (∑ g, μ (⋃ i ∈ S g, J i)) ≤ (M : ℝ≥0∞)*R)
    (hE : (∑ g, ∫⁻ x, f g x ∂μ) ≤ ((b*M : ℝ≥0) : ℝ≥0∞)*R) :
    (∑ i ∈ v23833Cuts J d (V23833Bad S J d a (C*b*M) U), μ (J i)) ≤
      R/(C : ℝ≥0∞) +
      (ENNReal.ofReal (2 + Real.log (2+(C:ℝ)*(M:ℝ))/Real.log 2) *
        (((b*M : ℝ≥0) : ℝ≥0∞)*R))/(U : ℝ≥0∞) := by
  have hC0 : C ≠ 0 := by intro h; rw [h] at hC; norm_num at hC
  have hM0 : M ≠ 0 := by intro h; rw [h] at hM; norm_num at hM
  have hT : C*b*M ≠ 0 := mul_ne_zero (mul_ne_zero hC0 hb) hM0
  have he : (((b*M : ℝ≥0) : ℝ≥0∞)*R)/(↑(C*b*M) : ℝ≥0∞) ≤ R/(C : ℝ≥0∞) := by
    have hz : ((b*M : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast mul_ne_zero hb hM0
    have hf : ((b*M : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := by simp
    have hc : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC0
    have hcf : (C : ℝ≥0∞) ≠ ⊤ := by simp
    have hden : (↑(C*b*M) : ℝ≥0∞) = (C : ℝ≥0∞)*((b*M : ℝ≥0) : ℝ≥0∞) := by
      simp [mul_assoc]
    rw [hden]
    simp only [div_eq_mul_inv]
    have hinv : ((C : ℝ≥0∞)*((b*M : ℝ≥0) : ℝ≥0∞))⁻¹ =
        (C : ℝ≥0∞)⁻¹*((b*M : ℝ≥0) : ℝ≥0∞)⁻¹ := by
      first | exact ENNReal.mul_inv (Or.inl hc) (Or.inl hz) | exact?
    rw [hinv]
    calc
      _ = (((b*M : ℝ≥0) : ℝ≥0∞)*((b*M : ℝ≥0) : ℝ≥0∞)⁻¹)*(R*(C : ℝ≥0∞)⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hz hf,one_mul]

  calc
    _ ≤ _ := v23834_common_cut_bound μ S J d a f (C*b*M) U hT hU hm hlam havg
    _ ≤ _ := by
      apply add_le_add
      · exact (show (∑ g, ∫⁻ x, f g x ∂μ)/(↑(C*b*M) : ℝ≥0∞) ≤
          (((b*M : ℝ≥0) : ℝ≥0∞)*R)/(↑(C*b*M) : ℝ≥0∞) by
          simpa only [div_eq_mul_inv] using _root_.mul_le_mul_left hE ((↑(C*b*M) : ℝ≥0∞)⁻¹)).trans he
      · simpa only [div_eq_mul_inv] using _root_.mul_le_mul_left
          (v23834_hull_log_trunc μ S J d a f b C M hb hC hM R hm hlam havg hsupp hE) ((U : ℝ≥0∞)⁻¹)

#print axioms v23834_max_measurable
#print axioms v23834_double_point
#print axioms v23834_base_point
#print axioms v23834_level_integral
#print axioms v23834_dyadic_trunc
#print axioms v23834_log_horizon
#print axioms v23834_hull_distribution
#print axioms v23834_joint_markov
#print axioms v23834_hull_measurable
#print axioms v23834_hull_support
#print axioms v23834_hull_log_trunc
#print axioms v23834_common_cut_bound
#print axioms v23834_common_log_loss
end OpenAI086
