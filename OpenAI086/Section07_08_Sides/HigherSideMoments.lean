import OpenAI086.Section07_08_Sides.IndependentSideSigns

/-! Lemma 7.2 (p.56), Lemma 7.4 (p.61): sixth and eighth sign
moments via one-coordinate symmetrization, and iterated stack moments.
The finite expectation is the actual uniform sign cube, not an assumed
moment bound. Spatial restrictions and the short-block estimate remain open. -/
namespace OpenAI086
open scoped BigOperators

section Average
variable {Ω : Type*} [Fintype Ω]

theorem v23837_avg_mono (f g : Ω → ℝ) (h : ∀ s, f s ≤ g s) :
    v23836Avg f ≤ v23836Avg g := by
  unfold v23836Avg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => h s)) (by positivity)

theorem v23837_avg_add (f g : Ω → ℝ) :
    v23836Avg (fun s => f s + g s) = v23836Avg f + v23836Avg g := by
  simp [v23836Avg, Finset.sum_add_distrib, mul_add]

theorem v23837_avg_scale (f : Ω → ℝ) (c : ℝ) :
    v23836Avg (fun s => c*f s) = c*v23836Avg f := by
  rw [show (fun s => c*f s) = (fun s => f s*c) by funext s; ring,
    v23836_avg_mul_const]
  ring

theorem v23837_avg_nonneg (f : Ω → ℝ) (h : ∀ s, 0 ≤ f s) :
    0 ≤ v23836Avg f := by
  unfold v23836Avg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun s _ => h s))
end Average

section Symmetry
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

noncomputable def v23837Partial (S : Finset I) (x : I → X) (s : I → Bool) : X :=
  ∑ i ∈ S, (v23836Sign s i : ℝ) • x i

/-- Averaging over the whole cube is invariant under flipping one sign. -/
theorem v23837_avg_flip (i : I) (f : (I → Bool) → ℝ) :
    v23836Avg (fun s => f (v23836Flip i s)) = v23836Avg f := by
  unfold v23836Avg
  rw [Equiv.sum_comp (v23836Flip i) f]

theorem v23837_partial_flip (S : Finset I) (x : I → X) (i : I)
    (hi : i ∉ S) (s : I → Bool) :
    v23837Partial S x (v23836Flip i s) = v23837Partial S x s := by
  unfold v23837Partial
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≠ i := fun e => hi (e ▸ hj)
  rw [v23836_flip_sign, if_neg h]

/-- The distribution of the new partial sum is the symmetric mixture of
adding and subtracting a fixed vector. No independence premise is needed. -/
theorem v23837_insert_moment (S : Finset I) (x : I → X) (i : I)
    (hi : i ∉ S) (k : ℕ) :
    v23836Avg (fun s => ‖v23837Partial (insert i S) x s‖^k) =
    v23836Avg (fun s => (‖v23837Partial S x s + x i‖^k +
      ‖v23837Partial S x s - x i‖^k)/2) := by
  let f (s : I → Bool) := ‖v23837Partial (insert i S) x s‖^k
  have hpoint (s : I → Bool) : f s + f (v23836Flip i s) =
      ‖v23837Partial S x s + x i‖^k + ‖v23837Partial S x s - x i‖^k := by
    dsimp [f]
    simp only [v23837Partial, Finset.sum_insert hi]
    change ‖(v23836Sign s i : ℝ) • x i + v23837Partial S x s‖^k +
      ‖(v23836Sign (v23836Flip i s) i : ℝ) • x i +
        v23837Partial S x (v23836Flip i s)‖^k = _
    rw [v23837_partial_flip S x i hi s, v23836_flip_sign, if_pos rfl]
    cases h : s i <;> simp [v23836Sign, h, sub_eq_add_neg, add_comm]
  change v23836Avg f = _
  calc
    _ = (v23836Avg f + v23836Avg (fun s => f (v23836Flip i s)))/2 := by
      rw [v23837_avg_flip]; ring
    _ = v23836Avg (fun s => (f s + f (v23836Flip i s))/2) := by
      simp_rw [div_eq_mul_inv, v23836_avg_mul_const, v23837_avg_add]
    _ = _ := by simp only [hpoint]

/-- Both signs of the squared norm have an explicit inner-product formula. -/
theorem v23837_pair_norm (u v : X) :
    ‖u+v‖^2 = ‖u‖^2+‖v‖^2+2*inner ℝ u v ∧
    ‖u-v‖^2 = ‖u‖^2+‖v‖^2-2*inner ℝ u v := by
  constructor
  · rw [norm_add_sq_real]; ring
  · rw [norm_sub_sq_real]; ring

/-- The sixth and eighth symmetrized powers are dominated by the scalar
Rademacher binomial expansion with the two vector norms as coefficients. -/
theorem v23837_pair_bounds (u v : X) :
    let a := ‖u‖^2
    let b := ‖v‖^2
    (‖u+v‖^6+‖u-v‖^6)/2 ≤ a^3+15*a^2*b+15*a*b^2+b^3 ∧
    (‖u+v‖^8+‖u-v‖^8)/2 ≤ a^4+28*a^3*b+70*a^2*b^2+28*a*b^3+b^4 := by
  let a := ‖u‖^2
  let b := ‖v‖^2
  let c := inner ℝ u v
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hc : c^2 ≤ a*b := by
    have h : |c| ≤ ‖u‖*‖v‖ := by
      simpa [c, Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) u v)
    have h' := pow_le_pow_left₀ (abs_nonneg c) h 2
    simpa [a,b,mul_pow,sq_abs] using h'
  have hc4 : c^4 ≤ (a*b)^2 := by
    simpa [pow_mul] using (pow_le_pow_left₀ (sq_nonneg c) hc 2)
  have h6 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 12*(a+b) by positivity)
  have h8 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 24*(a+b)^2 by positivity)
  have h8' := mul_le_mul_of_nonneg_left hc4 (show (0:ℝ) ≤ 16 by norm_num)
  obtain ⟨hp,hm⟩ := v23837_pair_norm u v
  change (‖u+v‖^6+‖u-v‖^6)/2 ≤ _ ∧ (‖u+v‖^8+‖u-v‖^8)/2 ≤ _
  constructor
  · rw [show (6:ℕ)=2*3 by norm_num, pow_mul, pow_mul, hp, hm]
    change ((a+b+2*c)^3+(a+b-2*c)^3)/2 ≤ _
    nlinarith only [h6]
  · rw [show (8:ℕ)=2*4 by norm_num, pow_mul, pow_mul, hp, hm]
    change ((a+b+2*c)^4+(a+b-2*c)^4)/2 ≤ _
    nlinarith only [h8,h8']

/-- Second and fourth moments for an arbitrary subset of the sign cube.
The original sign space is unchanged, with zero coefficients elsewhere. -/
theorem v23837_partial_low (S : Finset I) (x : I → X) :
    v23836Avg (fun s => ‖v23837Partial S x s‖^2) = ∑ i ∈ S, ‖x i‖^2 ∧
    v23836Avg (fun s => ‖v23837Partial S x s‖^4) ≤ 3*(∑ i ∈ S, ‖x i‖^2)^2 := by
  classical
  let y (i : I) := if i ∈ S then x i else 0
  have he (s : I → Bool) : (∑ i, (v23836Sign s i : ℝ) • y i) =
      v23837Partial S x s := by
    simp [y, v23837Partial, Finset.sum_filter, smul_ite]
  have hn : (∑ i, ‖y i‖^2) = ∑ i ∈ S, ‖x i‖^2 := by
    calc
      _ = ∑ i, if i ∈ S then ‖x i‖^2 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [y,hi]
      _ = _ := by rw [← Finset.sum_filter]; simp
  constructor
  · simpa only [he, hn] using v23836_second_moment y
  · simpa only [he, hn] using v23836_fourth_moment y

/-- Induction on the active set, using the lower moments at the same
partial sum. The constants are the scalar Gaussian even moments. -/
theorem v23837_partial_high (S : Finset I) (x : I → X) :
    v23836Avg (fun s => ‖v23837Partial S x s‖^6) ≤ 15*(∑ i ∈ S, ‖x i‖^2)^3 ∧
    v23836Avg (fun s => ‖v23837Partial S x s‖^8) ≤ 105*(∑ i ∈ S, ‖x i‖^2)^4 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [v23837Partial, v23836_avg_const]
  | @insert i S hi ih =>
    let A := ∑ j ∈ S, ‖x j‖^2
    let b := ‖x i‖^2
    let f (s : I → Bool) := ‖v23837Partial S x s‖
    have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hb : 0 ≤ b := sq_nonneg _
    obtain ⟨h2,h4⟩ := v23837_partial_low S x
    obtain ⟨h6,h8⟩ := ih
    change v23836Avg (fun s => f s^2) = A at h2
    change v23836Avg (fun s => f s^4) ≤ 3*A^2 at h4
    change v23836Avg (fun s => f s^6) ≤ 15*A^3 at h6
    change v23836Avg (fun s => f s^8) ≤ 105*A^4 at h8
    have h6p (s : I → Bool) := (v23837_pair_bounds (v23837Partial S x s) (x i)).1
    have h8p (s : I → Bool) := (v23837_pair_bounds (v23837Partial S x s) (x i)).2
    rw [Finset.sum_insert hi]
    change _ ≤ 15*(b+A)^3 ∧ _ ≤ 105*(b+A)^4
    constructor
    · rw [v23837_insert_moment S x i hi]
      calc
        _ ≤ v23836Avg (fun s => f s^6 + (15*b)*f s^4 + (15*b^2)*f s^2 + b^3) := by
          apply v23837_avg_mono
          intro s
          calc
            _ ≤ _ := h6p s
            _ = _ := by dsimp [f,b]; ring
        _ = v23836Avg (fun s => f s^6) + (15*b)*v23836Avg (fun s => f s^4) +
            (15*b^2)*v23836Avg (fun s => f s^2) + b^3 := by
          simp only [v23837_avg_add, v23837_avg_scale, v23836_avg_const]
        _ ≤ 15*A^3 + (15*b)*(3*A^2) + (15*b^2)*A + b^3 := by
          rw [h2]
          exact add_le_add_right (add_le_add_right (add_le_add h6
            (mul_le_mul_of_nonneg_left h4 (by positivity))) _) _
        _ ≤ _ := by nlinarith only [show 0 ≤ b^3 by positivity]
    · rw [v23837_insert_moment S x i hi]
      calc
        _ ≤ v23836Avg (fun s => f s^8 + (28*b)*f s^6 + (70*b^2)*f s^4 +
            (28*b^3)*f s^2 + b^4) := by
          apply v23837_avg_mono
          intro s
          calc
            _ ≤ _ := h8p s
            _ = _ := by dsimp [f,b]; ring
        _ = v23836Avg (fun s => f s^8) + (28*b)*v23836Avg (fun s => f s^6) +
            (70*b^2)*v23836Avg (fun s => f s^4) + (28*b^3)*v23836Avg (fun s => f s^2) + b^4 := by
          simp only [v23837_avg_add, v23837_avg_scale, v23836_avg_const]
        _ ≤ 105*A^4 + (28*b)*(15*A^3) + (70*b^2)*(3*A^2) + (28*b^3)*A + b^4 := by
          rw [h2]
          exact add_le_add_right (add_le_add_right (add_le_add (add_le_add h8
            (mul_le_mul_of_nonneg_left h6 (by positivity)))
            (mul_le_mul_of_nonneg_left h4 (by positivity))) _) _
        _ ≤ _ := by
          nlinarith only [show 0 ≤ A*b^3 by positivity, show 0 ≤ b^4 by positivity]

theorem v23837_eighth_moment (x : I → X) :
    v23836Avg (fun (s : I → Bool) => ‖∑ i, (v23836Sign s i : ℝ) • x i‖^8) ≤
      105*(∑ i, ‖x i‖^2)^4 := by
  simpa [v23837Partial] using (v23837_partial_high Finset.univ x).2

end Symmetry

/-- Fourth-power Jensen from two applications of weighted square Jensen. -/
theorem v23837_weighted_fourth {I : Type*} [Fintype I] (w f : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∑ i, w i*f i)^4 ≤ ∑ i, w i*(f i)^4 := by
  have h1 := v23835_weighted_square w f hw hs
  have h2 := v23835_weighted_square w (fun i => (f i)^2) hw hs
  calc
    _ = ((∑ i, w i*f i)^2)^2 := by ring
    _ ≤ (∑ i, w i*(f i)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ _ := by simpa only [← pow_mul] using h2

/-- Summing nonnegative random sizes, with moments scaled by their
individual deterministic energies. Zero energies are handled separately. -/
theorem v23837_sum_fourth {Ω I : Type*} [Fintype Ω] [Fintype I]
    [Nonempty Ω] (f : Ω → I → ℝ) (a : I → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (ha : ∀ i, 0 ≤ a i) (hf : ∀ s i, 0 ≤ f s i)
    (hz : ∀ i, a i = 0 → ∀ s, f s i = 0)
    (hm : ∀ i, v23836Avg (fun s => (f s i)^4) ≤ C*(a i)^4) :
    v23836Avg (fun s => (∑ i, f s i)^4) ≤ C*(∑ i, a i)^4 := by
  classical
  let A := ∑ i, a i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => ha i)
  by_cases h0 : A = 0
  · have hai (i : I) : a i = 0 := by
      have h := Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)
      change a i ≤ A at h
      linarith [ha i]
    change v23836Avg (fun s => (∑ i, f s i)^4) ≤ C*A^4
    simp [show ∀ s i, f s i = 0 from fun s i => hz i (hai i) s, h0, v23836_avg_const]
  · have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm h0)
    let w (i : I) := a i/A
    let g (s : Ω) (i : I) := f s i/a i
    have hw (i : I) : 0 ≤ w i := div_nonneg (ha i) hA
    have hs : ∑ i, w i = 1 := by
      simp only [w, ← Finset.sum_div]
      change A/A = 1
      exact div_self h0
    have he (s : Ω) : (∑ i, w i*g s i) = (∑ i, f s i)/A := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : a i = 0
      · simp [w,g,hi,hz i hi s]
      · dsimp [w,g]; field_simp [h0,hi]
    have hg (i : I) : v23836Avg (fun s => (g s i)^4) ≤ C := by
      by_cases hi : a i = 0
      · simpa [g,hi,v23836_avg_const] using hC
      · simp only [g, div_pow, div_eq_mul_inv, v23836_avg_mul_const]
        calc
          _ ≤ (C*(a i)^4)*((a i)^4)⁻¹ := mul_le_mul_of_nonneg_right (hm i) (by positivity)
          _ = C := by field_simp [hi]
    have hpoint (s : Ω) : (∑ i, f s i)^4 ≤ A^4*(∑ i, w i*(g s i)^4) := by
      have h := v23837_weighted_fourth w (g s) hw hs
      rw [he, div_pow, div_le_iff₀ (pow_pos hpos 4)] at h
      simpa [mul_comm] using h
    calc
      _ ≤ v23836Avg (fun s => A^4*(∑ i, w i*(g s i)^4)) := v23837_avg_mono _ _ hpoint
      _ = A^4*(∑ i, w i*v23836Avg (fun s => (g s i)^4)) := by
        simp only [v23837_avg_scale, v23836_avg_sum]
      _ ≤ A^4*(∑ i, w i*C) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hg i) (hw i))) (by positivity)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]; ring

/-- Actual double-family eighth moment, with no dimension or band-count
loss. This supplies the moment needed by the heavy-slot clipping step. -/
theorem v23837_double_eighth {I P X : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] [DecidableEq P] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x : I → P → X) :
    v23836Avg (fun (s : P → Bool) => v23836Avg (fun (e : I → Bool) =>
      ‖∑ i, (v23836Sign e i : ℝ) • (∑ p, (v23836Sign s p : ℝ) • x i p)‖^8)) ≤
      11025*(∑ i, ∑ p, ‖x i p‖^2)^4 := by
  let y (s : P → Bool) (i : I) := ∑ p, (v23836Sign s p : ℝ) • x i p
  let a (i : I) := ∑ p, ‖x i p‖^2
  have hzero (i : I) (hi : a i = 0) (s : P → Bool) : ‖y s i‖^2 = 0 := by
    have hz (p : P) : x i p = 0 := by
      have h := Finset.single_le_sum (f := fun p => ‖x i p‖^2)
        (fun p _ => sq_nonneg _) (Finset.mem_univ p)
      change ‖x i p‖^2 ≤ a i at h
      have hnorm : ‖x i p‖ = 0 := by nlinarith [norm_nonneg (x i p)]
      exact norm_eq_zero.mp hnorm
    simp [y,hz]
  have hmoment (i : I) : v23836Avg (fun s => (‖y s i‖^2)^4) ≤ 105*(a i)^4 := by
    simpa [y,a,← pow_mul] using v23837_eighth_moment (x i)
  calc
    _ ≤ v23836Avg (fun s => 105*(∑ i, ‖y s i‖^2)^4) := by
      apply v23837_avg_mono
      intro s
      exact v23837_eighth_moment (y s)
    _ = 105*v23836Avg (fun s => (∑ i, ‖y s i‖^2)^4) := v23837_avg_scale _ _
    _ ≤ 105*(105*(∑ i, a i)^4) := mul_le_mul_of_nonneg_left
      (v23837_sum_fourth (fun s i => ‖y s i‖^2) a 105 (by norm_num)
        (fun i => Finset.sum_nonneg (fun p _ => sq_nonneg _))
        (fun s i => sq_nonneg _) hzero hmoment) (by norm_num)
    _ = _ := by dsimp [a]; ring

end OpenAI086

#print axioms OpenAI086.v23837_avg_mono
#print axioms OpenAI086.v23837_avg_add
#print axioms OpenAI086.v23837_avg_scale
#print axioms OpenAI086.v23837_avg_nonneg
#print axioms OpenAI086.v23837_avg_flip
#print axioms OpenAI086.v23837_partial_flip
#print axioms OpenAI086.v23837_insert_moment
#print axioms OpenAI086.v23837_pair_norm
#print axioms OpenAI086.v23837_pair_bounds
#print axioms OpenAI086.v23837_partial_low
#print axioms OpenAI086.v23837_partial_high
#print axioms OpenAI086.v23837_eighth_moment
#print axioms OpenAI086.v23837_weighted_fourth
#print axioms OpenAI086.v23837_sum_fourth
#print axioms OpenAI086.v23837_double_eighth
