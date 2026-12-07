import OpenAI086.Section07_08_Sides.GroupPathPower

/-! Section 7.7, p.62: measure-weighted sparse hull charging. The good
sets are disjoint within a configuration, not between configurations.
The paired-band comparison is an explicit input. Uncompiled candidates. -/
noncomputable section
namespace OpenAI086
open MeasureTheory Set

/-- At most one good piece of a given configuration contains a point. -/
theorem v23832_disjoint_indicator {Ω Q : Type*} [Fintype Q]
    (E : Q → Set Ω) (a : Q → ℝ) (x : Ω) (K : ℝ) (hK : 0 ≤ K)
    (hd : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (ha : ∀ i, x ∈ E i → a i ≤ K) :
    (∑ i, (E i).indicator (fun _ : Ω => a i) x) ≤ K := by
  classical
  by_cases hx : ∃ i, x ∈ E i
  · obtain ⟨i, hi⟩ := hx
    rw [Finset.sum_eq_single i]
    · simpa [hi] using ha i hi
    · intro j _ hj
      have hn : x ∉ E j := fun h => (Set.disjoint_left.mp (hd j i hj)) h hi
      simp [hn]
    · simp
  · have hn : ∀ i, x ∉ E i := fun i hi => hx ⟨i, hi⟩
    simpa [hn] using hK

/-- The groupwise square-maximal caps give a pointwise product cap. -/
theorem v23832_hull_pair {G : Type*} [Fintype G]
    (ma mb : G → ℝ) (A B : ℝ)
    (ha : ∀ g, 0 ≤ ma g) (hb : ∀ g, 0 ≤ mb g)
    (hA : ∑ g, ma g ≤ A) (hB : ∑ g, mb g ≤ B) :
    (∑ g, Real.sqrt (ma g)*Real.sqrt (mb g)) ≤ Real.sqrt A*Real.sqrt B := by
  have h := v23831_group_pair (fun g => Real.sqrt (ma g)) (fun g => Real.sqrt (mb g))
  unfold v23831GroupSize at h
  have ea : (∑ g, (Real.sqrt (ma g))^2) = ∑ g, ma g :=
    Finset.sum_congr rfl fun g _ => Real.sq_sqrt (ha g)
  have eb : (∑ g, (Real.sqrt (mb g))^2) = ∑ g, mb g :=
    Finset.sum_congr rfl fun g _ => Real.sq_sqrt (hb g)
  rw [ea, eb] at h
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Actual measure charging, with the exact sparse constant 8/7.
`Q` is a finite enumeration of pieces; unused pieces can be empty.
The supplied maxima dominate the squared piece-root sizes on good sets. -/
theorem v23832_sparse_hull_charge {Ω G Q : Type*} [MeasurableSpace Ω]
    [Fintype G] [Fintype Q] (μ : Measure Ω) [IsFiniteMeasure μ]
    (J E : G → Q → Set Ω) (a b : G → Q → ℝ)
    (ma mb : G → Ω → ℝ) (A B : ℝ)
    (hm : ∀ g i, MeasurableSet (E g i))
    (hsize : ∀ g i, (7/8:ℝ)*(μ (J g i)).toReal ≤ (μ (E g i)).toReal)
    (hd : ∀ g i j, i ≠ j → Disjoint (E g i) (E g j))
    (ha : ∀ g i, 0 ≤ a g i) (hb : ∀ g i, 0 ≤ b g i)
    (hmax : ∀ᵐ x ∂μ,
      (∀ g, 0 ≤ ma g x ∧ 0 ≤ mb g x) ∧
      (∀ g i, x ∈ E g i → (a g i)^2 ≤ ma g x ∧ (b g i)^2 ≤ mb g x) ∧
      (∑ g, ma g x) ≤ A ∧ (∑ g, mb g x) ≤ B) :
    (∑ g, ∑ i, (μ (J g i)).toReal*(a g i*b g i)) ≤
      (8/7:ℝ)*(Real.sqrt A*Real.sqrt B)*(μ univ).toReal := by
  classical
  have hcharge := v23831_integrate_path_cap μ (Finset.univ : Finset (G × Q))
    (fun gi => E gi.1 gi.2) (fun gi => a gi.1 gi.2*b gi.1 gi.2)
    (Real.sqrt A*Real.sqrt B) (fun gi _ => hm gi.1 gi.2) (by
      filter_upwards [hmax] with x hx
      rw [Fintype.sum_prod_type]
      calc
        _ ≤ ∑ g, Real.sqrt (ma g x)*Real.sqrt (mb g x) := by
          apply Finset.sum_le_sum
          intro g _
          apply v23832_disjoint_indicator (E g) (fun i => a g i*b g i) x _
            (by positivity) (hd g)
          intro i hi
          have hh := hx.2.1 g i hi
          have h1 := Real.sqrt_le_sqrt hh.1
          have h2 := Real.sqrt_le_sqrt hh.2
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (ha g i)] at h1
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (hb g i)] at h2
          exact mul_le_mul h1 h2 (hb g i) (Real.sqrt_nonneg _)
        _ ≤ _ := v23832_hull_pair (fun g => ma g x) (fun g => mb g x) A B
          (fun g => (hx.1 g).1) (fun g => (hx.1 g).2) hx.2.2.1 hx.2.2.2)
  rw [Fintype.sum_prod_type] at hcharge
  calc
    _ ≤ ∑ g, ∑ i, (8/7:ℝ)*((μ (E g i)).toReal*(a g i*b g i)) := by
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_right (hsize g i) (mul_nonneg (ha g i) (hb g i))
      linarith
    _ = (8/7:ℝ)*(∑ g, ∑ i, (μ (E g i)).toReal*(a g i*b g i)) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcharge (by norm_num)

/-- The band coefficient is outside the *coupled* short-block cost.
No independent absolute sum over band labels is introduced. -/
theorem v23832_near_band_scale {G Q : Type*} [Fintype G] [Fintype Q]
    (cost mass : G → Q → ℝ) (P G0 H R : ℝ)
    (hP : 0 < P) (hG : 0 ≤ G0) (hH : 0 ≤ H)
    (hcost : ∀ g i, cost g i ≤ (H/P)*mass g i)
    (hmass : (∑ g, ∑ i, mass g i) ≤ (8/7:ℝ)*
      (Real.sqrt (P*G0)*Real.sqrt G0)*R) :
    (∑ g, ∑ i, cost g i) ≤ (8/7:ℝ)*H*G0/Real.sqrt P*R := by
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  have hs2 : (Real.sqrt P)^2 = P := Real.sq_sqrt hP.le
  calc
    _ ≤ ∑ g, ∑ i, (H/P)*mass g i := by
      exact Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ => hcost g i
    _ = (H/P)*(∑ g, ∑ i, mass g i) := by simp only [Finset.mul_sum]
    _ ≤ (H/P)*((8/7:ℝ)*(Real.sqrt (P*G0)*Real.sqrt G0)*R) :=
      mul_le_mul_of_nonneg_left hmass (div_nonneg hH hP.le)
    _ = _ := by
      have hratio : Real.sqrt P / P = 1 / Real.sqrt P := by
        apply (div_eq_div_iff (ne_of_gt hP) (ne_of_gt hs)).2
        nlinarith [hs2]
      rw [Real.sqrt_mul hP.le]
      calc
        _ = (8/7:ℝ)*H*(Real.sqrt P/P)*(Real.sqrt G0*Real.sqrt G0)*R := by ring
        _ = _ := by rw [hratio, ← pow_two, Real.sq_sqrt hG]; ring

#print axioms v23832_disjoint_indicator
#print axioms v23832_hull_pair
#print axioms v23832_sparse_hull_charge
#print axioms v23832_near_band_scale
end OpenAI086
