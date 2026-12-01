import OpenAI086.PaperProofs.PaperHeightFinalWrappers

/-! V114/V232: rational-coordinate counterexample to a hypothetical dimension-free
annulus estimate (not the printed Lemma 3.5(2)), and sharper envelopes for the
scalar, supremum and vector estimates. All are proof candidates until
checked by the pinned Lean kernel. No bound on ξ or on depths is added. -/
noncomputable section
namespace OpenAI086
open scoped BigOperators

/-- Each positive coordinate is itself a height-one rational evaluation. -/
theorem v114_coordinate_height (d B : ℕ) (ξ : Fin d → ℝ) (i : Fin d)
    (hB : 1 ≤ B) (hi : 0 < ξ i) : v34HeightValue d B ξ (ξ i) := by
  classical
  let p : Fin d → ℤ := fun j => if j = i then 1 else 0
  let q : Fin d → ℕ := fun _ => 1
  refine ⟨hi,p,q,?_,?_,?_⟩
  · intro j
    have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
    by_cases hj : j = i <;> simp [p,hj] <;> linarith
  · intro j
    exact ⟨by simp [q], by simpa [q] using hB⟩
  · unfold v34Eval
    have he : (∑ j : Fin d, ((p j : ℝ)/(q j : ℝ))*ξ j) = ξ i := by
      calc
        _ = ((p i : ℝ)/(q i : ℝ))*ξ i := by
          apply Finset.sum_eq_single i
          · intro j _ hj
            simp [p,q,hj]
          · simp
        _ = ξ i := by simp [p,q]
    rw [he, abs_of_pos hi]

/-- Convert the exact log-coordinate windows into the physical scale
inequality with r=1, ℓ=1 and annulus [1,2^L]. -/
theorem v114_log_window_actual (v : ℝ) (k n : ℤ) (L : ℕ)
    (hv : 0 < v) (hlog : Real.log v = (k:ℝ)*Real.log 2)
    (hn : v31LogWindow k n (L:ℤ)) :
    1 ≤ v35Scale 1 1 n*v ∧ v35Scale 1 1 n*v ≤ (2:ℝ)^L := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 0 < v35Scale 1 1 n*v := by unfold v35Scale; positivity
  have hb : 0 < (2:ℝ)^L := by positivity
  have he := v36_log_scaled 1 v 1 n (by norm_num) hv
  rw [hlog] at he
  unfold v31LogWindow at hn
  have h1 : (0:ℝ) ≤ (k:ℝ)-(n:ℝ) := by exact_mod_cast hn.1
  have h2' : (k:ℝ)-(n:ℝ) ≤ (L:ℝ) := by exact_mod_cast hn.2
  have he' : Real.log (v35Scale 1 1 n*v) = ((k:ℝ)-(n:ℝ))*Real.log 2 := by
    calc
      _ = _ := he
      _ = _ := by simp [Real.log_one] <;> ring
  constructor
  · apply (Real.log_le_log_iff (by norm_num : (0:ℝ)<1) hs).mp
    rw [Real.log_one,he']
    exact mul_nonneg h1 h2.le
  · apply (Real.log_le_log_iff hs hb).mp
    rw [he',Real.log_pow]
    exact mul_le_mul_of_nonneg_right h2' h2.le

/-- Counterexample in the *actual* rational evaluation set, not just in
logarithmic coordinates. For every L>0 there are at least 2(L+1)
qualifying scales at d=B=2. The real frequency is unrestricted. -/
theorem v114_actual_two_windows (L : ℕ) (hL : 0 < L) :
    ∃ ξ : Fin 2 → ℝ,
      2*(L+1) ≤ (v36Qualifying (v34Values 2 2 ξ) 1 1 ((2:ℝ)^L) 1).card := by
  classical
  let ξ : Fin 2 → ℝ := fun i => if i = 0 then 1 else (2:ℝ)^(3*L)
  have hval0 : v34HeightValue 2 2 ξ 1 := by
    have h := v114_coordinate_height 2 2 ξ 0 (by norm_num) (by simp [ξ] <;> positivity)
    simpa [ξ] using h
  have hval1 : v34HeightValue 2 2 ξ ((2:ℝ)^(3*L)) := by
    have h := v114_coordinate_height 2 2 ξ 1 (by norm_num) (by simp [ξ] <;> positivity)
    simpa [ξ] using h
  obtain ⟨S,hS,hwindow⟩ := v31_two_scale_windows L hL
  refine ⟨ξ,?_⟩
  rw [← hS]
  apply Finset.card_le_card
  intro n hn
  have hβ : (1:ℝ) ≤ (2:ℝ)^L := one_le_pow₀ (by norm_num) _
  apply (v36_mem_qualifying (v34Values 2 2 ξ) 1 1 ((2:ℝ)^L) 1 n
    (fun v hv => ((v34_mem_values 2 2 ξ v).mp hv).1)
    (by norm_num) (by norm_num) hβ (by norm_num)).mpr
  rcases hwindow n hn with ha | hb
  · exact ⟨1,(v34_mem_values 2 2 ξ 1).mpr hval0,
      v114_log_window_actual 1 0 n L (by norm_num) (by simp) ha⟩
  · have hlog : Real.log ((2:ℝ)^(3*L)) = ((3*(L:ℤ):ℤ):ℝ)*Real.log 2 := by
      rw [Real.log_pow]
      push_cast <;> ring
    exact ⟨(2:ℝ)^(3*L),(v34_mem_values 2 2 ξ _).mpr hval1,
      v114_log_window_actual _ _ n L (by positivity) hlog hb⟩

/-- No fixed additive constant K can save the coefficient one in front
of the width log₂(2β/α)=L+1 in a hypothetical coefficient-one bound.
The historical declaration name is retained for compatibility; the PDF has
C(d+1)^4 multiplying BOTH logarithms, and is not refuted. -/
theorem v114_printed_scale_bound_false (K : ℝ) :
    ∃ (L : ℕ) (ξ : Fin 2 → ℝ),
      K+Real.log (2*((2:ℝ)^L))/Real.log 2 <
        ((v36Qualifying (v34Values 2 2 ξ) 1 1 ((2:ℝ)^L) 1).card:ℝ) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max K 0)
  have hLpos : 0 < L := by
    have h : (0:ℝ) < L := (le_max_right K 0).trans_lt hL
    exact_mod_cast h
  obtain ⟨ξ,hξ⟩ := v114_actual_two_windows L hLpos
  have hK : K < (L:ℝ) := (le_max_left K 0).trans_lt hL
  have hc : 2*((L:ℝ)+1) ≤
      ((v36Qualifying (v34Values 2 2 ξ) 1 1 ((2:ℝ)^L) 1).card:ℝ) := by
    exact_mod_cast hξ
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog : Real.log (2*((2:ℝ)^L))/Real.log 2 = (L:ℝ)+1 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    field_simp [h2] <;> ring
  refine ⟨L,ξ,?_⟩
  rw [hlog]
  linarith

/-- Explicit width budget for the corrected lemma. -/
def v114WidthBudget (d B : ℕ) : ℝ :=
  4*((d:ℝ)+1)^2*(Real.log (2*(B:ℝ))/Real.log 2)

def v114BinBudget (d B : ℕ) : ℝ := (d:ℝ)*(2*v114WidthBudget d B+2)

/-- Polynomial-logarithmic bound for the number of all occupied bins. -/
theorem v114_bin_budget (d B : ℕ) (hd : 1 ≤ d) (hB : 2 ≤ B) :
    (d:ℝ)*(2*v34Width d B+2) ≤ v114BinBudget d B := by
  have h := v35_height_width_bound d B hd hB
  unfold v114BinBudget v114WidthBudget
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- All parts of the scalar height lemma, with corrected scale-width
cost and explicit quantitative bounds, in a single interface. -/
theorem v114_scalar_height_bins (d B : ℕ) (ξ : Fin d → ℝ)
    (hd : 1 ≤ d) (hB : 2 ≤ B) :
    (∃ P : Finset ℝ, P.card ≤ d ∧ ∀ v, v34HeightValue d B ξ v →
      ∃ p ∈ P, |Real.log v/Real.log 2-p| ≤ v114WidthBudget d B) ∧
    ((v34HeightBins d B ξ).card:ℝ) ≤ v114BinBudget d B ∧
    (∀ (r α β : ℝ) (l : ℕ), 0 < r → 0 < α → α ≤ β → (l=1 ∨ l=2) →
      ((v36Qualifying (v34Values d B ξ) r α β l).card:ℝ) ≤
        v114BinBudget d B+(d:ℝ)*((Real.log β-Real.log α)/Real.log 2)) ∧
    (∀ (r ε : ℝ) (l : ℕ), 0 < r → 0 ≤ ε → (l=1 ∨ l=2) →
      Summable (v35TailMax (v34Values d B ξ) r l ε) ∧
      (∑' n : ℤ, v35TailMax (v34Values d B ξ) r l ε n) ≤
        4*ε*v114BinBudget d B) := by
  have hw : v34Width d B ≤ v114WidthBudget d B := v35_height_width_bound d B hd hB
  have hbin := v114_bin_budget d B hd hB
  refine ⟨?_, (v34_height_bin_count d B ξ).trans hbin, ?_, ?_⟩
  · obtain ⟨P,hP,hcover⟩ := v34_height_log_cover d B ξ
    refine ⟨P,hP,?_⟩
    intro v hv
    obtain ⟨p,hp,hpv⟩ := hcover v hv
    exact ⟨p,hp,hpv.trans hw⟩
  · intro r α β l hr hα hαβ hl
    have hlpos : 0 < l := by rcases hl with h|h <;> omega
    have h := v36_actual_qualifying_count d B l ξ r α β hr hα hαβ hlpos
    let U := (Real.log β-Real.log α)/Real.log 2
    have hu : 0 ≤ U := div_nonneg (sub_nonneg.mpr (Real.log_le_log hα hαβ)) (by positivity)
    have hW := v34_width_nonneg d B
    have hd0 : (0:ℝ) ≤ d := by positivity
    have hh : (2*v34Width d B+U)/(l:ℝ) ≤ 2*v34Width d B+U := by
      rcases hl with h1|h2
      · simp [h1]
      · rw [h2]
        norm_num <;> linarith
    change _ ≤ v114BinBudget d B+(d:ℝ)*U
    calc
      _ ≤ (d:ℝ)*((2*v34Width d B+U)/(l:ℝ)+1) := h
      _ ≤ (d:ℝ)*(2*v34Width d B+U+2) :=
        mul_le_mul_of_nonneg_left (by linarith) hd0
      _ = (d:ℝ)*(2*v34Width d B+2)+(d:ℝ)*U := by ring
      _ ≤ _ := add_le_add_right hbin _
  · intro r ε l hr hε hl
    obtain ⟨hs,ht⟩ := v35_height_real_tail d B ξ r ε l hr hε hl
    refine ⟨hs,ht.trans ?_⟩
    calc
      _ ≤ v114BinBudget d B*(4*ε) := mul_le_mul_of_nonneg_right hbin (by positivity)
      _ = _ := by ring

/-- The vector norm bin count has only the additional d log h cost. -/
theorem v114_vector_bins {I : Type*} [Fintype I] (d B h : ℕ)
    (ξ : Fin d → ℝ) (a : I → Fin h → ℝ) (hd : 1 ≤ d) (hB : 2 ≤ B)
    (hh : 1 ≤ h) (ha : ∀ i j, a i j = 0 ∨ v34HeightValue d B ξ |a i j|) :
    (((v35VectorValues h a).image v35Bin).card:ℝ) ≤
      v114BinBudget d B+(d:ℝ)*Real.log (h:ℝ)/(2*Real.log 2) := by
  have hb := v114_bin_budget d B hd hB
  calc
    _ ≤ (d:ℝ)*(2*v34Width d B+Real.log (h:ℝ)/(2*Real.log 2)+2) :=
      v35_vector_bin_count d B h ξ a hh ha
    _ = (d:ℝ)*(2*v34Width d B+2)+(d:ℝ)*Real.log (h:ℝ)/(2*Real.log 2) := by ring
    _ ≤ _ := add_le_add_right hb _

/-- The full vector qualifying set, with the corrected annulus-width cost. -/
theorem v114_vector_scales {I : Type*} [Fintype I] (d B h l : ℕ)
    (ξ : Fin d → ℝ) (a : I → Fin h → ℝ) (hd : 1 ≤ d) (hB : 2 ≤ B)
    (hh : 1 ≤ h) (ha : ∀ i j, a i j = 0 ∨ v34HeightValue d B ξ |a i j|)
    (r α β : ℝ) (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β) (hl : l=1 ∨ l=2) :
    ((v36Qualifying (v35VectorValues h a) r α β l).card:ℝ) ≤
      v114BinBudget d B+(d:ℝ)*(Real.log (h:ℝ)/(2*Real.log 2)+
      (Real.log β-Real.log α)/Real.log 2) := by
  have hlpos : 0 < l := by rcases hl with h|h <;> omega
  have hs := v36_vector_full_scale_count d B h l ξ a hh ha r α β hr hα hαβ hlpos
  let U := Real.log (h:ℝ)/(2*Real.log 2)+(Real.log β-Real.log α)/Real.log 2
  have hu : 0 ≤ U := by
    dsimp [U]
    exact add_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hh)) (by positivity))
      (div_nonneg (sub_nonneg.mpr (Real.log_le_log hα hαβ)) (by positivity))
  have hw := v34_width_nonneg d B
  have hd0 : (0:ℝ) ≤ d := by positivity
  have hdiv : (2*v34Width d B+U)/(l:ℝ) ≤ 2*v34Width d B+U := by
    rcases hl with h1|h2
    · simp [h1]
    · rw [h2]
      norm_num <;> linarith
  change _ ≤ v114BinBudget d B+(d:ℝ)*U
  calc
    _ ≤ (d:ℝ)*((2*v34Width d B+U)/(l:ℝ)+1) := by simpa only [U,add_assoc] using hs
    _ ≤ (d:ℝ)*(2*v34Width d B+U+2) := mul_le_mul_of_nonneg_left (by linarith) hd0
    _ = (d:ℝ)*(2*v34Width d B+2)+(d:ℝ)*U := by ring
    _ ≤ _ := add_le_add_right (v114_bin_budget d B hd hB) _

/-- The summable vector tails have the same explicit bin budget. -/
theorem v114_vector_tail {I : Type*} [Fintype I] (d B h : ℕ)
    (ξ : Fin d → ℝ) (a : I → Fin h → ℝ) (hd : 1 ≤ d) (hB : 2 ≤ B)
    (hh : 1 ≤ h) (ha : ∀ i j, a i j = 0 ∨ v34HeightValue d B ξ |a i j|)
    (r ε : ℝ) (l : ℕ) (hr : 0 < r) (hε : 0 ≤ ε) (hl : l=1 ∨ l=2) :
    Summable (v35TailMax (v35VectorValues h a) r l ε) ∧
      (∑' n : ℤ, v35TailMax (v35VectorValues h a) r l ε n) ≤
      4*ε*(v114BinBudget d B+(d:ℝ)*Real.log (h:ℝ)/(2*Real.log 2)) := by
  obtain ⟨hs,ht⟩ := v35_vector_real_tail d B h ξ a hh ha r ε l hr hε hl
  have hb := v114_bin_budget d B hd hB
  refine ⟨hs,ht.trans ?_⟩
  calc
    _ = ((d:ℝ)*(2*v34Width d B+2)+(d:ℝ)*Real.log (h:ℝ)/(2*Real.log 2))*(4*ε) := by ring
    _ ≤ (v114BinBudget d B+(d:ℝ)*Real.log (h:ℝ)/(2*Real.log 2))*(4*ε) :=
      mul_le_mul_of_nonneg_right (add_le_add_right hb _) (by positivity)
    _ = _ := by ring

/-! V232: paper-faithful supremum estimates and exact vector-tail semantics.
The printed Lemma 3.5(2) already has the dimension-dependent factor
outside the sum of logarithms. The sharper estimates below retain the
per-packet annulus cost. -/

/-- A family of finite suprema has the same explicit scalar bin budget,
with no dependence on the number of members of the family. -/
theorem v232_sup_height_bins {I : Type*} (d B : ℕ) (ξ : Fin d → ℝ)
    (F : I → Finset ℝ) (hd : 1 ≤ d) (hB : 2 ≤ B)
    (hF : ∀ i, ∀ v ∈ F i, v = 0 ∨ v34HeightValue d B ξ v) :
    (∃ P : Finset ℝ, P.card ≤ d ∧ ∀ i, 0 < v36SupMagnitude (F i) →
      ∃ p ∈ P, |Real.log (v36SupMagnitude (F i))/Real.log 2-p| ≤
        v114WidthBudget d B) ∧
    (((v36SupValues d B ξ F).image v35Bin).card : ℝ) ≤ v114BinBudget d B ∧
    (∀ (r α β : ℝ) (l : ℕ), 0 < r → 0 < α → α ≤ β → (l=1 ∨ l=2) →
      {n : ℤ | ∃ i, α ≤ v35Scale r l n*v36SupMagnitude (F i) ∧
        v35Scale r l n*v36SupMagnitude (F i) ≤ β}.Finite ∧
      ((v36Qualifying (v36SupValues d B ξ F) r α β l).card : ℝ) ≤
        v114BinBudget d B+(d:ℝ)*((Real.log β-Real.log α)/Real.log 2)) ∧
    (∀ (r ε : ℝ) (l : ℕ), 0 < r → 0 ≤ ε → (l=1 ∨ l=2) →
      Summable (v35TailMax (v36SupValues d B ξ F) r l ε) ∧
      (∑' n : ℤ, v35TailMax (v36SupValues d B ξ F) r l ε n) ≤
        4*ε*v114BinBudget d B) := by
  have hw := v35_height_width_bound d B hd hB
  have hb := v114_bin_budget d B hd hB
  obtain ⟨hc,hbins⟩ := v36_sup_log_bins d B ξ F hF
  refine ⟨?_,hbins.trans hb,?_,?_⟩
  · obtain ⟨P,hP,hcover⟩ := hc
    refine ⟨P,hP,?_⟩
    intro i hi
    obtain ⟨p,hp,hclose⟩ := hcover i hi
    exact ⟨p,hp,hclose.trans hw⟩
  · intro r α β l hr hα hab hl
    have hlpos : 0 < l := by rcases hl with h|h <;> omega
    refine ⟨v36_sup_qualifying_finite d B l ξ F hF r α β hr hα hab hlpos,?_⟩
    have hc := v36_sup_scale_count d B l ξ F r α β hr hα hab hlpos
    let U := (Real.log β-Real.log α)/Real.log 2
    have hu : 0 ≤ U := div_nonneg (sub_nonneg.mpr (Real.log_le_log hα hab)) (by positivity)
    have hW := v34_width_nonneg d B
    have hdiv : (2*v34Width d B+U)/(l:ℝ) ≤ 2*v34Width d B+U := by
      rcases hl with h|h
      · simp [h]
      · rw [h]; norm_num <;> linarith
    change _ ≤ v114BinBudget d B+(d:ℝ)*U
    calc
      _ ≤ (d:ℝ)*((2*v34Width d B+U)/(l:ℝ)+1) := hc
      _ ≤ (d:ℝ)*(2*v34Width d B+U+2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (d:ℝ)*(2*v34Width d B+2)+(d:ℝ)*U := by ring
      _ ≤ _ := add_le_add_right hb _
  · intro r ε l hr he hl
    obtain ⟨hs,ht⟩ := v36_sup_real_tail d B ξ F hF r ε l hr he hl
    refine ⟨hs,ht.trans ?_⟩
    calc
      _ ≤ v114BinBudget d B*(4*ε) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring

/-- The vector-tail maximum is exactly the nonnegative least upper bound
of the eligible scaled norms from the original indexed family. -/
theorem v232_vector_tail_characterization {I : Type*} [Fintype I]
    (h l : ℕ) (a : I → Fin h → ℝ) (r ε M : ℝ) (n : ℤ) :
    v35TailMax (v35VectorValues h a) r l ε n ≤ M ↔
      0 ≤ M ∧ ∀ i, v35Scale r l n*v35VectorNorm h (a i) ≤ ε →
        v35Scale r l n*v35VectorNorm h (a i) ≤ M := by
  classical
  constructor
  · intro hm
    have hM := (v35_tail_nonneg (v35VectorValues h a) r l ε n).trans hm
    refine ⟨hM,?_⟩
    intro i hi
    by_cases hp : 0 < v35VectorNorm h (a i)
    · have hv : v35VectorNorm h (a i) ∈ v35VectorValues h a := by
        unfold v35VectorValues
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hp⟩
      exact (v35_tail_dominates _ r l ε n _ hv hi).trans hm
    · have hz : v35VectorNorm h (a i) = 0 :=
        le_antisymm (le_of_not_gt hp) (Real.sqrt_nonneg _)
      simpa [hz] using hM
  · rintro ⟨hM,hm⟩
    by_cases hp : 0 < v35TailMax (v35VectorValues h a) r l ε n
    · obtain ⟨v,hv,he,hval⟩ := v35_tail_witness _ r l ε n hp
      unfold v35VectorValues at hv
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
      rw [hval,← hi]
      apply hm i
      rwa [hi]
    · exact (le_of_not_gt hp).trans hM

/-- Actual log packets expressed as intervals with left endpoints.
Their width is twice the radius; the arbitrary frequency is unchanged. -/
theorem v232_scalar_interval_cover (d B : ℕ) (ξ : Fin d → ℝ)
    (hd : 1 ≤ d) (hB : 2 ≤ B) :
    ∃ P : Finset ℝ, P.card ≤ d ∧ ∀ v, v34HeightValue d B ξ v →
      ∃ p ∈ P, p ≤ Real.log v/Real.log 2 ∧
        Real.log v/Real.log 2 ≤ p+2*v114WidthBudget d B := by
  classical
  obtain ⟨P,hP,hcover⟩ := (v114_scalar_height_bins d B ξ hd hB).1
  refine ⟨P.image (fun p => p-v114WidthBudget d B),
    Finset.card_image_le.trans hP,?_⟩
  intro v hv
  obtain ⟨p,hp,hclose⟩ := hcover v hv
  rw [abs_le] at hclose
  refine ⟨p-v114WidthBudget d B,Finset.mem_image.mpr ⟨p,hp,rfl⟩,?_,?_⟩ <;> linarith

end OpenAI086
