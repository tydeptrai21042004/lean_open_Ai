import OpenAI086.Finite.FiniteDyadicBlockIndexBounds
import OpenAI086.PaperProofs.PaperLemma33Submodules
import OpenAI086.Section07_08_Sides.RollingEnergy
import OpenAI086.Combined.SideBounds

/-! Lemma 7.4, pp. 60–61. Binary positions in an arbitrary additive
space, product jumps on any monotone grid of actual nested subspaces,
and the common-input rolling energy reduction. Spatial endpoint locality,
construction of certified input restrictions, and full Eq. (18) remain open. -/
namespace OpenAI086
open scoped BigOperators

/-- Positions are differences of fixed functions, not functions refitted
when the use set changes. The prefix algorithm is the existing one. -/
theorem v23835_binary_difference {X : Type*} [AddCommGroup X]
    (W : ℕ → X) (k : ℕ) : ∀ b n : ℕ, n ≤ 2^k →
    ((finiteDyadicPrefixBlocks k b n).map
      (fun a => W (a.1+a.2)-W a.1)).sum = W (b+n)-W b := by
  induction k with
  | zero =>
    intro b n hn
    have hn' : n ≤ 1 := by simpa using hn
    have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> simp [finiteDyadicPrefixBlocks]
  | succ k ih =>
    intro b n hn
    by_cases hf : n = 2^(k+1)
    · subst n
      simp [finiteDyadicPrefixBlocks]
    · by_cases hl : n ≤ 2^k
      · simpa [finiteDyadicPrefixBlocks, hf, hl] using ih b n hl
      · have hp : 2^(k+1) = 2^k+2^k := by simp [pow_succ, mul_two]
        have hr : n-2^k ≤ 2^k := by omega
        have he : b+2^k+(n-2^k) = b+n := by omega
        simp only [finiteDyadicPrefixBlocks, if_neg hf, if_neg hl,
          List.map_cons, List.sum_cons]
        rw [ih (b+2^k) (n-2^k) hr, he]
        abel

/-- A base position plus a finite list of fixed block positions. -/
theorem v23835_fixed_prefix {X : Type*} [AddCommGroup X]
    (W : ℕ → X) (k b n : ℕ) (hn : n ≤ 2^k) :
    W (b+n) = W b + ((finiteDyadicPrefixBlocks k 0 n).map
      (fun a => W (b+(a.1+a.2))-W (b+a.1))).sum := by
  have h := v23835_binary_difference (fun t => W (b+t)) k 0 n hn
  simp only [zero_add] at h
  rw [h]
  abel

/-- Every chosen position ends before its use, with alignment measured
relative to the common block start. At most one per width. -/
theorem v23835_prefix_positions (k n : ℕ) (hn : n ≤ 2^k) :
    ((finiteDyadicPrefixBlocks k 0 n).map Prod.snd).Nodup ∧
    (finiteDyadicPrefixBlocks k 0 n).length ≤ k+1 ∧
    ∀ a ∈ finiteDyadicPrefixBlocks k 0 n,
      a.1+a.2 ≤ n ∧ a.2 ∣ a.1 ∧ ∃ j ≤ k, a.2 = 2^j := by
  refine ⟨finite_dyadic_prefix_widths_nodup k 0 n hn,
    finite_dyadic_prefix_length_le k 0 n hn, ?_⟩
  intro a ha
  refine ⟨?_, finite_dyadic_prefix_block_aligned k 0 n hn (dvd_zero _) a ha,
    finite_dyadic_width_is_power_two k 0 n hn a ha⟩
  simpa using (finite_dyadic_prefix_block_inside k 0 n hn a ha).2

section Products
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Ordered products of actual orthogonal projections indexed by time. -/
noncomputable def v23835TimeProduct (V : ℕ → ℕ → Submodule ℂ X)
    [∀ i n, (V i n).HasOrthogonalProjection] (t : ℕ) : ℕ → X →+ X
  | 0 => AddMonoidHom.id X
  | m+1 => ((V m t).starProjection.toLinearMap.toAddMonoidHom).comp
      (v23835TimeProduct V t m)

theorem v23835_grid_product {N : ℕ} (V : ℕ → ℕ → Submodule ℂ X)
    [∀ i n, (V i n).HasOrthogonalProjection] (f : Fin (N+1) → ℕ)
    (n : Fin (N+1)) (m : ℕ) :
    v19FiniteProduct (fun i k => (V i (f k)).starProjection.toLinearMap.toAddMonoidHom)
      n m = v23835TimeProduct V (f n) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [v19FiniteProduct, v23835TimeProduct, ih]

/-- A whole grid, rather than all unit jumps charged with the grid width.
This works for every monotone list of endpoints, including dyadic grids. -/
theorem v23835_product_grid_energy {N : ℕ} (m : ℕ)
    (V : ℕ → ℕ → Submodule ℂ X) [∀ i n, (V i n).HasOrthogonalProjection]
    (hV : ∀ i, Monotone (V i)) (f : Fin (N+1) → ℕ) (hf : Monotone f) (x : X) :
    (∑ n : Fin N, ‖v23835TimeProduct V (f n.succ) m x -
      v23835TimeProduct V (f n.castSucc) m x‖^2) ≤
      (m:ℝ)^2*(v20PaperL N)^(2*(m-1))*‖x‖^2 := by
  have h := v22_submodule_variation (𝕜 := ℂ) m (fun i n => V i (f n))
    (fun i a b hab => hV i (hf hab)) x
  simpa only [v23835_grid_product] using h

/-- A bound for the logarithmic grid length in terms of one common
window exponent. No dependence on the grid spacing is introduced. -/
theorem v23835_grid_log (N k : ℕ) (h : N+1 ≤ 2^k) :
    v20PaperL N ≤ (k:ℝ)+1 := by
  have hh := v20_clog_minimal N k h
  unfold v20PaperL
  exact add_le_add_right (by exact_mod_cast hh) 1

/-- Restricting a stack via contractions can only decrease its energy. -/
theorem v23835_restricted_grid {N : ℕ} (m : ℕ)
    (V : ℕ → ℕ → Submodule ℂ X) [∀ i n, (V i n).HasOrthogonalProjection]
    (hV : ∀ i, Monotone (V i)) (f : Fin (N+1) → ℕ) (hf : Monotone f)
    (R : Fin N → X →+ X) (hR : ∀ n x, ‖R n x‖ ≤ ‖x‖) (x : X) :
    (∑ n : Fin N, ‖R n (v23835TimeProduct V (f n.succ) m x -
      v23835TimeProduct V (f n.castSucc) m x)‖^2) ≤
      (m:ℝ)^2*(v20PaperL N)^(2*(m-1))*‖x‖^2 := by
  refine le_trans (Finset.sum_le_sum ?_) (v23835_product_grid_energy m V hV f hf x)
  intro n _
  exact pow_le_pow_left₀ (norm_nonneg _) (hR n _) 2
/-- Actual nested projection products are contractions, with no
commutation needed. The realification is the same as in RollingEnergy. -/
theorem v23835_product_contract (V : ℕ → ℕ → Submodule ℂ X)
    [∀ i n, (V i n).HasOrthogonalProjection] (t m : ℕ) (x : X) :
    ‖v23835TimeProduct V t m x‖ ≤ ‖x‖ := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  have hp (i : ℕ) (y : X) : ‖(V i t).starProjection y‖ ≤ ‖y‖ := by
    have h := v19_real_projection_contract
      ((V i t).starProjection.toLinearMap.toAddMonoidHom)
      (by
        intro u v
        change (inner ℂ ((V i t).starProjection u) v).re =
          (inner ℂ u ((V i t).starProjection v)).re
        rw [v22_starProjection_symmetric])
      (fun z => (V i t).starProjection_mem_subspace_eq_self
        ((V i t).starProjection_apply_mem z)) y
    change ‖(V i t).starProjection y‖^2 ≤ ‖y‖^2 at h
    nlinarith [norm_nonneg ((V i t).starProjection y), norm_nonneg y]
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change ‖(V m t).starProjection (v23835TimeProduct V t m x)‖ ≤ ‖x‖
    exact (hp m _).trans ih

/-- One fixed length configuration, including its base position, on
any grid inside a binary window. -/
theorem v23835_linear_stack_energy {N : ℕ} (k m : ℕ) (hk : N+1 ≤ 2^k)
    (V : ℕ → ℕ → Submodule ℂ X) [∀ i n, (V i n).HasOrthogonalProjection]
    (hV : ∀ i, Monotone (V i)) (f : Fin (N+1) → ℕ) (hf : Monotone f) (x : X) :
    ‖v23835TimeProduct V (f 0) m x‖^2 +
      (∑ n : Fin N, ‖v23835TimeProduct V (f n.succ) m x -
        v23835TimeProduct V (f n.castSucc) m x‖^2) ≤
      (1+(m:ℝ)^2*((k:ℝ)+1)^(2*(m-1)))*‖x‖^2 := by
  have hb := pow_le_pow_left₀ (norm_nonneg _)
    (v23835_product_contract V (f 0) m x) 2
  have hj := v23835_product_grid_energy m V hV f hf x
  have hl : 0 ≤ v20PaperL N := by unfold v20PaperL; positivity
  have hp := pow_le_pow_left₀ hl (v23835_grid_log N k hk) (2*(m-1))
  calc
    _ ≤ ‖x‖^2 + (m:ℝ)^2*(v20PaperL N)^(2*(m-1))*‖x‖^2 := add_le_add hb hj
    _ ≤ ‖x‖^2 + (m:ℝ)^2*((k:ℝ)+1)^(2*(m-1))*‖x‖^2 := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (sq_nonneg _)) _
    _ = _ := by ring
end Products

section CoupledAverage
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Scalar Jensen for a probability vector, proved by its variance. -/
theorem v23835_weighted_square {A : Type*} [Fintype A]
    (w a : A → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    (∑ j, w j*a j)^2 ≤ ∑ j, w j*(a j)^2 := by
  let z : ℝ := ∑ j, w j*a j
  have h : 0 ≤ ∑ j, w j*(a j-z)^2 :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (sq_nonneg _))
  have he : (∑ j, w j*(a j-z)^2) =
      (∑ j, w j*(a j)^2)-2*z*z+z^2 := by
    calc
      _ = ∑ j, (w j*(a j)^2 - (2*z)*(w j*a j) + z^2*w j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hs, mul_one] <;> rfl
  rw [he] at h
  change z^2 ≤ _
  nlinarith

/-- Jensen in the Hilbert-space stack positions, with the SAME weights
at all times. No number-of-pad-choices multiplier. -/
theorem v23835_coupled_average {A I : Type*} [Fintype A] [Fintype I]
    (w : A → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (D : A → I → X) (B : ℝ) (hB : ∀ j, (∑ i, ‖D j i‖^2) ≤ B) :
    (∑ i, ‖∑ j, w j • D j i‖^2) ≤ B := by
  have hpoint (i : I) : ‖∑ j, w j • D j i‖^2 ≤ ∑ j, w j*‖D j i‖^2 := by
    have hn : ‖∑ j, w j • D j i‖ ≤ ∑ j, w j*‖D j i‖ := by
      calc
        _ ≤ ∑ j, ‖w j • D j i‖ := norm_sum_le _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw j)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      (v23835_weighted_square w (fun j => ‖D j i‖) hw hs)
  calc
    _ ≤ ∑ i, ∑ j, w j*‖D j i‖^2 := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = ∑ j, w j*(∑ i, ‖D j i‖^2) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ j, w j*B := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hB j) (hw j))
    _ = B := by rw [← Finset.sum_mul, hs, one_mul]

/-- The coupled average of a difference is exactly the difference of
the two averaged outputs, provided the weights are fixed across time. -/
theorem v23835_average_jump {A : Type*} [Fintype A]
    (w : A → ℝ) (U V : A → X) :
    (∑ j, w j • U j)-(∑ j, w j • V j) = ∑ j, w j • (U j-V j) := by
  simp only [smul_sub, Finset.sum_sub_distrib]
end CoupledAverage

section Rolling
variable {X : Type*} [NormedAddCommGroup X]

/-- A selected rolling jump splits into a directly controlled variation
and a product-jump term. The latter is charged using a common input. -/
theorem v23835_rolling_jump_sq (Tr Tt : X →+ X)
    (hT : ∀ x, ‖Tt x‖ ≤ ‖x‖) (Zr Zt Zb : X) :
    ‖Tt (Zt-Zb)-Tr (Zr-Zb)‖^2 ≤
      2*‖Zt-Zr‖^2+2*‖Tt (Zr-Zb)-Tr (Zr-Zb)‖^2 := by
  rw [v26_rolling_stack_increment]
  have h := norm_add_le (Tt (Zt-Zr)) (Tt (Zr-Zb)-Tr (Zr-Zb))
  have h' : ‖Tt (Zt-Zr)+(Tt (Zr-Zb)-Tr (Zr-Zb))‖ ≤
      ‖Zt-Zr‖+‖Tt (Zr-Zb)-Tr (Zr-Zb)‖ :=
    h.trans (add_le_add_right (hT _) _)
  have hh := pow_le_pow_left₀ (norm_nonneg _) h' 2
  nlinarith [sq_nonneg (‖Zt-Zr‖-‖Tt (Zr-Zb)-Tr (Zr-Zb)‖)]

/-- Sum the two terms over a collection without introducing its size.
The actual certified endpoint variation and the common-input estimate
are the two separate premises needed in the manuscript. -/
theorem v23835_rolling_energy {I : Type*} (S : Finset I)
    (Tr Tt : I → X →+ X) (hT : ∀ i x, ‖Tt i x‖ ≤ ‖x‖)
    (Zr Zt Zb : I → X) (A B : ℝ)
    (hA : (∑ i ∈ S, ‖Zt i-Zr i‖^2) ≤ A)
    (hB : (∑ i ∈ S, ‖Tt i (Zr i-Zb i)-Tr i (Zr i-Zb i)‖^2) ≤ B) :
    (∑ i ∈ S, ‖Tt i (Zt i-Zb i)-Tr i (Zr i-Zb i)‖^2) ≤ 2*A+2*B := by
  calc
    _ ≤ ∑ i ∈ S, (2*‖Zt i-Zr i‖^2+2*‖Tt i (Zr i-Zb i)-Tr i (Zr i-Zb i)‖^2) :=
      Finset.sum_le_sum (fun i _ => v23835_rolling_jump_sq (Tr i) (Tt i) (hT i) _ _ _)
    _ = 2*(∑ i ∈ S, ‖Zt i-Zr i‖^2)+2*(∑ i ∈ S, ‖Tt i (Zr i-Zb i)-Tr i (Zr i-Zb i)‖^2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith
end Rolling
end OpenAI086

#print axioms OpenAI086.v23835_binary_difference
#print axioms OpenAI086.v23835_fixed_prefix
#print axioms OpenAI086.v23835_prefix_positions
#print axioms OpenAI086.v23835_grid_product
#print axioms OpenAI086.v23835_product_grid_energy
#print axioms OpenAI086.v23835_grid_log
#print axioms OpenAI086.v23835_restricted_grid
#print axioms OpenAI086.v23835_rolling_jump_sq
#print axioms OpenAI086.v23835_rolling_energy

#print axioms OpenAI086.v23835_weighted_square
#print axioms OpenAI086.v23835_coupled_average
#print axioms OpenAI086.v23835_average_jump

#print axioms OpenAI086.v23835_product_contract
#print axioms OpenAI086.v23835_linear_stack_energy
