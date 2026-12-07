import OpenAI086.Section07_08_Sides.FixedSideStacks

/-! Lemma 7.4, p.61: uniform finite sign spaces, exact independent
position/band selection and Hilbert-space second and single-family fourth moments. Higher and iterated fourth moments,
spatial endpoint locality and the full Eq. (18) are separate obligations. -/
namespace OpenAI086
open scoped BigOperators

noncomputable def v23836Avg {Ω K : Type*} [Fintype Ω] [Field K]
    (f : Ω → K) : K := (Fintype.card Ω : K)⁻¹ * ∑ s, f s

def v23836Sign {I K : Type*} [One K] [Neg K] (s : I → Bool) (i : I) : K :=
  if s i then 1 else -1

/-- Coordinate flip is an involutive permutation of the entire sign cube. -/
def v23836Flip {I : Type*} [DecidableEq I] (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun s j := if j = i then !s j else s j
  invFun s j := if j = i then !s j else s j
  left_inv s := by funext j; by_cases h : j = i <;> simp [h]
  right_inv s := by funext j; by_cases h : j = i <;> simp [h]

theorem v23836_sign_sq {I K : Type*} [Field K] (s : I → Bool) (i : I) :
    (v23836Sign s i : K) * v23836Sign s i = 1 := by
  cases h : s i <;> simp [v23836Sign, h]

theorem v23836_flip_sign {I K : Type*} [DecidableEq I] [Field K]
    (s : I → Bool) (i j : I) :
    (v23836Sign (v23836Flip i s) j : K) =
      if j = i then -v23836Sign s j else v23836Sign s j := by
  by_cases h : j = i <;> cases hs : s j <;> simp [v23836Sign, v23836Flip, h, hs]

theorem v23836_avg_const {Ω K : Type*} [Fintype Ω] [Nonempty Ω]
    [Field K] [CharZero K] (c : K) : v23836Avg (fun _ : Ω => c) = c := by
  have h : (Fintype.card Ω : K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := Ω)))
  simp [v23836Avg, nsmul_eq_mul, h, ← mul_assoc]

theorem v23836_avg_sum {Ω I K : Type*} [Fintype Ω] [Fintype I] [Field K]
    (f : Ω → I → K) : v23836Avg (fun s => ∑ i, f s i) =
      ∑ i, v23836Avg (fun s => f s i) := by
  unfold v23836Avg
  rw [Finset.sum_comm, Finset.mul_sum]

theorem v23836_avg_mul_const {Ω K : Type*} [Fintype Ω] [Field K]
    (f : Ω → K) (c : K) : v23836Avg (fun s => f s*c) = v23836Avg f*c := by
  unfold v23836Avg
  rw [← Finset.sum_mul, mul_assoc]

theorem v23836_avg_neg {Ω K : Type*} [Fintype Ω] [Field K] (f : Ω → K) :
    v23836Avg (fun s => -f s) = -v23836Avg f := by
  simp [v23836Avg, Finset.sum_neg_distrib]

/-- An odd integrand under a sign flip has zero uniform average. -/
theorem v23836_flip_cancel {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (i : I) (f : (I → Bool) → K)
    (hf : ∀ s, f (v23836Flip i s) = -f s) : v23836Avg f = 0 := by
  have he : v23836Avg (fun s => f (v23836Flip i s)) = v23836Avg f := by
    unfold v23836Avg
    rw [Equiv.sum_comp (v23836Flip i) f]
  simp only [hf, v23836_avg_neg] at he
  have hz : (2 : K)*v23836Avg f = 0 := by
    calc
      _ = v23836Avg f + v23836Avg f := by ring
      _ = v23836Avg f + -v23836Avg f := congrArg (fun x => v23836Avg f + x) he.symm
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- Covariance is derived from the explicit probability space, not assumed. -/
theorem v23836_covariance {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (i j : I) :
    v23836Avg (fun s => (v23836Sign s i : K)*v23836Sign s j) =
      if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp only [if_pos rfl, v23836_sign_sq]
    exact v23836_avg_const 1
  · rw [if_neg h]
    apply v23836_flip_cancel i
    intro s
    simp [v23836_flip_sign, h, Ne.symm h, neg_mul]

/-- Expectation selects both independent positions and the matching band.
The coefficient tensor may be complex, and may include arbitrary fixed
cell signs or paired-band coefficients. -/
theorem v23836_matched_selector {I J P K : Type*}
    [Fintype I] [Fintype J] [Fintype P] [DecidableEq I] [DecidableEq J]
    [DecidableEq P] [Field K] [CharZero K]
    (a : I) (b : J) (z : I → J → P → P → K) :
    v23836Avg (fun (e : I → Bool) => v23836Avg (fun (h : J → Bool) =>
      v23836Avg (fun (s : P → Bool) => ∑ i, ∑ j, ∑ p, ∑ q,
        ((v23836Sign e a : K)*v23836Sign e i)*
        ((v23836Sign h b : K)*v23836Sign h j)*
        ((v23836Sign s p : K)*v23836Sign s q)*z i j p q))) =
      ∑ p, z a b p p := by
  have hp (e : I → Bool) (h : J → Bool) (i : I) (j : J) (p q : P) :
      v23836Avg (fun (s : P → Bool) =>
        ((v23836Sign e a : K)*v23836Sign e i)*
        ((v23836Sign h b : K)*v23836Sign h j)*
        ((v23836Sign s p : K)*v23836Sign s q)*z i j p q) =
      (if p=q then 1 else 0)*
        (((v23836Sign e a : K)*v23836Sign e i)*
        ((v23836Sign h b : K)*v23836Sign h j)*z i j p q) := by
    rw [show (fun (s : P → Bool) =>
        ((v23836Sign e a : K)*v23836Sign e i)*
        ((v23836Sign h b : K)*v23836Sign h j)*
        ((v23836Sign s p : K)*v23836Sign s q)*z i j p q) =
        (fun s => ((v23836Sign s p : K)*v23836Sign s q)*
          (((v23836Sign e a : K)*v23836Sign e i)*
          ((v23836Sign h b : K)*v23836Sign h j)*z i j p q)) by funext s; ring]
    rw [v23836_avg_mul_const, v23836_covariance]
  have hj (e : I → Bool) (i : I) (j : J) (p : P) :
      v23836Avg (fun (h : J → Bool) =>
        ((v23836Sign e a : K)*v23836Sign e i)*
        ((v23836Sign h b : K)*v23836Sign h j)*z i j p p) =
      (if b=j then 1 else 0)*(((v23836Sign e a : K)*v23836Sign e i)*z i j p p) := by
    rw [show (fun (h : J → Bool) =>
      ((v23836Sign e a : K)*v23836Sign e i)*
      ((v23836Sign h b : K)*v23836Sign h j)*z i j p p) =
      (fun h => ((v23836Sign h b : K)*v23836Sign h j)*
        (((v23836Sign e a : K)*v23836Sign e i)*z i j p p)) by funext h; ring]
    rw [v23836_avg_mul_const, v23836_covariance]
  simp only [v23836_avg_sum, hp, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [hj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [v23836_avg_mul_const, v23836_covariance, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Fourth sign covariance: an index must appear an even number of
 times. This is the exact pairing rule, including the all-equal case. -/
theorem v23836_four_covariance {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] (i j k l : I) :
    v23836Avg (fun s => (v23836Sign s i : K)*v23836Sign s j*
      v23836Sign s k*v23836Sign s l) =
    if i=j then (if k=l then 1 else 0)
    else if i=k then (if j=l then 1 else 0)
    else if i=l then (if j=k then 1 else 0) else 0 := by
  by_cases hij : i=j
  · subst j
    simp only [if_pos rfl, v23836_sign_sq, one_mul]
    exact v23836_covariance k l
  · by_cases hik : i=k
    · subst k
      simp only [if_neg hij, if_pos rfl]
      rw [show (fun s : I → Bool => (v23836Sign s i : K)*v23836Sign s j*
          v23836Sign s i*v23836Sign s l) =
          (fun s => v23836Sign s j*v23836Sign s l) by
        funext s
        calc
          _ = ((v23836Sign s i : K)*v23836Sign s i)*
            (v23836Sign s j*v23836Sign s l) := by ring
          _ = _ := by rw [v23836_sign_sq, one_mul]]
      exact v23836_covariance j l
    · by_cases hil : i=l
      · subst l
        simp only [if_neg hij, if_neg hik, if_pos rfl]
        rw [show (fun s : I → Bool => (v23836Sign s i : K)*v23836Sign s j*
            v23836Sign s k*v23836Sign s i) =
            (fun s => v23836Sign s j*v23836Sign s k) by
          funext s
          calc
            _ = ((v23836Sign s i : K)*v23836Sign s i)*
              (v23836Sign s j*v23836Sign s k) := by ring
            _ = _ := by rw [v23836_sign_sq, one_mul]]
        exact v23836_covariance j k
      · simp only [if_neg hij, if_neg hik, if_neg hil]
        apply v23836_flip_cancel i
        intro s
        simp [v23836_flip_sign, Ne.symm hij, Ne.symm hik, Ne.symm hil, neg_mul]

/-- Pairing majorant, valid without double-counting the all-equal case
in the exact covariance (overcounting in the majorant is harmless). -/
theorem v23836_four_majorant {I : Type*} [Fintype I] [DecidableEq I]
    (i j k l : I) (c : ℝ) :
    v23836Avg (fun s => (v23836Sign s i : ℝ)*v23836Sign s j*
      v23836Sign s k*v23836Sign s l*c) ≤
    (if i=j ∧ k=l then |c| else 0)+
    (if i=k ∧ j=l then |c| else 0)+
    (if i=l ∧ j=k then |c| else 0) := by
  rw [v23836_avg_mul_const, v23836_four_covariance]
  by_cases h1 : i=j <;> by_cases h2 : i=k <;> by_cases h3 : i=l <;>
    by_cases h4 : k=l <;> by_cases h5 : j=l <;> by_cases h6 : j=k <;>
    simp [h1,h2,h3,h4,h5,h6] <;> linarith [abs_nonneg c, le_abs_self c]

section Moments
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Exact second moment for any real Hilbert-valued sign stack.
Complex Hilbert spaces can be realified without changing their norms. -/
theorem v23836_second_moment (x : I → X) :
    v23836Avg (fun (s : I → Bool) => ‖∑ i, (v23836Sign s i : ℝ) • x i‖^2) =
      ∑ i, ‖x i‖^2 := by
  have he (s : I → Bool) : ‖∑ i, (v23836Sign s i : ℝ) • x i‖^2 =
      ∑ i, ∑ j, ((v23836Sign s i : ℝ)*v23836Sign s j)*inner ℝ (x i) (x j) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [he, v23836_avg_sum, v23836_avg_mul_const, v23836_covariance,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true,
    real_inner_self_eq_norm_sq]

/-- The two sign families in a banded side can be iterated without
any additional factor in the second moment. -/
theorem v23836_double_second_moment {P : Type*} [Fintype P] [DecidableEq P]
    (x : I → P → X) :
    v23836Avg (fun (s : P → Bool) => v23836Avg (fun (e : I → Bool) =>
      ‖∑ i, (v23836Sign e i : ℝ) • (∑ p, (v23836Sign s p : ℝ) • x i p)‖^2)) =
      ∑ i, ∑ p, ‖x i p‖^2 := by
  simp only [v23836_second_moment, v23836_avg_sum]
/-- The fourth moment of a Hilbert-valued sign sum has no dimension
loss. The three pairings each contribute at most the squared energy. -/
theorem v23836_fourth_moment (x : I → X) :
    v23836Avg (fun (s : I → Bool) => ‖∑ i, (v23836Sign s i : ℝ) • x i‖^4) ≤
      3*(∑ i, ‖x i‖^2)^2 := by
  let a (i j : I) := inner ℝ (x i) (x j)
  let n (i : I) := ‖x i‖
  have he (s : I → Bool) : ‖∑ i, (v23836Sign s i : ℝ) • x i‖^2 =
      ∑ i, ∑ j, ((v23836Sign s i : ℝ)*v23836Sign s j)*a i j := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a]
    ring
  have hex (s : I → Bool) : ‖∑ i, (v23836Sign s i : ℝ) • x i‖^4 =
      ∑ i, ∑ j, ∑ k, ∑ l, (v23836Sign s i : ℝ)*v23836Sign s j*
        v23836Sign s k*v23836Sign s l*(a i j*a k l) := by
    rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, he, pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hn (i j : I) : |a i j| ≤ n i*n j := by
    simpa [a,n, Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (x i) (x j))
  have hprod (i j k l : I) : |a i j*a k l| ≤ n i*n j*n k*n l := by
    rw [abs_mul]
    calc
      _ ≤ (n i*n j)*(n k*n l) := mul_le_mul (hn i j) (hn k l)
        (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hpoint (i j k l : I) :
      v23836Avg (fun s => (v23836Sign s i : ℝ)*v23836Sign s j*
        v23836Sign s k*v23836Sign s l*(a i j*a k l)) ≤
      (if i=j ∧ k=l then n i*n j*n k*n l else 0)+
      (if i=k ∧ j=l then n i*n j*n k*n l else 0)+
      (if i=l ∧ j=k then n i*n j*n k*n l else 0) := by
    apply (v23836_four_majorant i j k l (a i j*a k l)).trans
    apply add_le_add (add_le_add ?_ ?_) ?_
    · split_ifs <;> first | exact hprod i j k l | exact le_rfl
    · split_ifs <;> first | exact hprod i j k l | exact le_rfl
    · split_ifs <;> first | exact hprod i j k l | exact le_rfl
  have hsum : (∑ i, ∑ j, n i*n i*n j*n j) = (∑ i, n i^2)^2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hs1 : (∑ i, ∑ j, ∑ k, ∑ l,
      if i=j ∧ k=l then n i*n j*n k*n l else 0) = (∑ i, n i^2)^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, if i=j then n i*n j*n k*n k else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : i=j <;> simp [h]
      _ = ∑ i, ∑ k, n i*n i*n k*n k := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp
      _ = _ := hsum
  have hs2 : (∑ i, ∑ j, ∑ k, ∑ l,
      if i=k ∧ j=l then n i*n j*n k*n l else 0) = (∑ i, n i^2)^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, if i=k then n i*n j*n k*n j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : i=k <;> simp [h]
      _ = ∑ i, ∑ j, n i*n i*n j*n j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] <;> ring
      _ = _ := hsum
  have hs3 : (∑ i, ∑ j, ∑ k, ∑ l,
      if i=l ∧ j=k then n i*n j*n k*n l else 0) = (∑ i, n i^2)^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, if j=k then n i*n j*n k*n i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : j=k <;> simp [h]
      _ = ∑ i, ∑ j, n i*n i*n j*n j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] <;> ring
      _ = _ := hsum
  simp only [hex, v23836_avg_sum]
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l,
        (if i=j ∧ k=l then n i*n j*n k*n l else 0)+
        (if i=k ∧ j=l then n i*n j*n k*n l else 0)+
        (if i=l ∧ j=k then n i*n j*n k*n l else 0) := by
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => hpoint i j k l))))
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      simp only [hs1, hs2, hs3]
      dsimp [n]
      ring

/-- Summing existing fixed-position energy bounds across all original
uses and configurations. The local energy hypothesis is required for
 every band; this does not construct the certified input functions. -/
theorem v23836_aggregate_bands {G P : Type*} [Fintype G] [Fintype P]
    (x : G → P → I → X) (e : G → ℝ) (E R : ℝ)
    (hlocal : ∀ g p, (∑ i, ‖x g p i‖^2) ≤ e g)
    (henergy : (∑ g, e g) ≤ E*R) :
    (∑ g, ∑ p, ∑ i, ‖x g p i‖^2) ≤ (Fintype.card P : ℝ)*E*R := by
  calc
    _ ≤ ∑ g, ∑ _p : P, e g := Finset.sum_le_sum (fun g _ =>
      Finset.sum_le_sum (fun p _ => hlocal g p))
    _ = (Fintype.card P : ℝ)*(∑ g, e g) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ (Fintype.card P : ℝ)*(E*R) := mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = _ := by ring

end Moments
end OpenAI086

#print axioms OpenAI086.v23836_sign_sq
#print axioms OpenAI086.v23836_flip_sign
#print axioms OpenAI086.v23836_avg_const
#print axioms OpenAI086.v23836_avg_sum
#print axioms OpenAI086.v23836_avg_mul_const
#print axioms OpenAI086.v23836_avg_neg
#print axioms OpenAI086.v23836_flip_cancel
#print axioms OpenAI086.v23836_covariance
#print axioms OpenAI086.v23836_matched_selector
#print axioms OpenAI086.v23836_second_moment
#print axioms OpenAI086.v23836_double_second_moment

#print axioms OpenAI086.v23836_four_covariance
#print axioms OpenAI086.v23836_four_majorant
#print axioms OpenAI086.v23836_fourth_moment

#print axioms OpenAI086.v23836_aggregate_bands
