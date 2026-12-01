import OpenAI086.Section04_QuadraticCharts.ActualShortReturns
import OpenAI086.PaperProofs.PaperCramerNumerators

/-! V213.1. Integer dual vectors and the rational slow projector on p.18.
The successive-minimum upper transference bound is still needed to
produce a full independent family of dual vectors. The lemmas below
implement the orthogonality and matrix steps after that selection. -/
noncomputable section
namespace OpenAI086
open scoped BigOperators

/-- Integral polar pairing smaller than one vanishes. -/
theorem v2131_polar_annihilation {d : ℕ} (q n : Fin d → ℤ)
    (h : |∑ i, (q i : ℝ)*(n i : ℝ)| < 1) :
    (∑ i, (q i : ℝ)*(n i : ℝ)) = 0 := by
  let z : ℤ := ∑ i, q i*n i
  have hz : (z : ℝ) = ∑ i, (q i : ℝ)*(n i : ℝ) := by
    simp [z]
  by_contra hn
  have hz0 : z ≠ 0 := by
    intro he
    apply hn
    rw [← hz, he, Int.cast_zero]
  have hh := v20_nonzero_integer_abs_cast z hz0
  rw [hz] at hh
  linarith

/-- Coordinate bounds of a polar vector from the two inclusions in K.
The hypotheses express the actual polar inequalities, restricted to
coordinate unit vectors in the two boxes. -/
theorem v2131_polar_coordinate_bounds {d k : ℕ}
    (q : Fin d → ℝ) (V : Fin d → Fin k → ℝ) (P T : ℝ)
    (hP : 0 < P)
    (hbox : ∀ i, |q i| ≤ T)
    (himage : ∀ j, |(∑ i, q i*V i j)/P| ≤ T) :
    (∀ i, |q i| ≤ T) ∧ (∀ j, |∑ i, q i*V i j| ≤ P*T) := by
  refine ⟨hbox, ?_⟩
  intro j
  have h := himage j
  rw [abs_div, abs_of_pos hP] at h
  simpa [mul_comm] using (div_le_iff₀ hP).mp h

/-- Integer Gram matrix of the selected polar rows. -/
def v2131Gram {r d : ℕ} (S : Matrix (Fin r) (Fin d) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => ∑ a, S i a*S j a

theorem v2131_gram_entry_bound {r d : ℕ} (S : Matrix (Fin r) (Fin d) ℤ)
    (H : ℝ) (hH : 0 ≤ H) (hS : ∀ i j, |(S i j : ℝ)| ≤ H) :
    ∀ i j, |(v2131Gram S i j : ℝ)| ≤ (d:ℝ)*H^2 := by
  intro i j
  simp only [v2131Gram, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ a : Fin d, |(S i a : ℝ)*(S j a : ℝ)| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin d))
        (fun a => (S i a : ℝ)*(S j a : ℝ))
    _ ≤ ∑ _a : Fin d, H^2 := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, pow_two]
      exact mul_le_mul (hS i a) (hS j a) (abs_nonneg _) hH
    _ = _ := by simp [nsmul_eq_mul]

/-- The normal-equation solution has a common integer denominator. The
numerator is obtained from the actual adjugate, not assumed rational. -/
theorem v2131_projector_column_rational {r d : ℕ}
    (S : Matrix (Fin r) (Fin d) ℤ) (j : Fin d) (c : Fin r → ℝ)
    (h : ∀ i, (∑ a, (v2131Gram S i a : ℝ)*c a) = (S i j : ℝ)) :
    ∃ N : Fin d → ℤ, ∀ i,
      ((v2131Gram S).det : ℝ)*(∑ a, (S a i : ℝ)*c a) = (N i : ℝ) := by
  let A := v2131Gram S
  let b : Fin r → ℤ := fun a => S a j
  let n := A.adjugate.mulVec b
  have hc := v21_adjugate_cramer A b c h
  refine ⟨fun i => ∑ a, S a i*n a, ?_⟩
  intro i
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (A.det : ℝ)*((S a i : ℝ)*c a) = (S a i : ℝ)*(n a : ℝ)
  rw [← hc a]
  ring

/-- Quantitative rational heights from the Gram system. The bound uses
Cramer's rule on the actual integer system and requires only nonsingularity
of the Gram matrix, not any bound on the horizontal frequencies. -/
theorem v2131_projector_column_height {r d : ℕ}
    (S : Matrix (Fin r) (Fin d) ℤ) (j : Fin d) (c : Fin r → ℝ)
    (H : ℝ) (hH : 1 ≤ H) (hS : ∀ i j, |(S i j : ℝ)| ≤ H)
    (hdet : (v2131Gram S).det ≠ 0)
    (h : ∀ i, (∑ a, (v2131Gram S i a : ℝ)*c a) = (S i j : ℝ)) :
    let B := 1 + (d:ℝ)*H^2 + H
    let D := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)*B^r
    ∃ N : Fin d → ℤ,
      1 ≤ |((v2131Gram S).det : ℝ)| ∧ |((v2131Gram S).det : ℝ)| ≤ D ∧
      ∀ i, ((v2131Gram S).det : ℝ)*(∑ a, (S a i : ℝ)*c a) = (N i : ℝ) ∧
        |(N i : ℝ)| ≤ H*(r:ℝ)*D := by
  dsimp only
  let A := v2131Gram S
  let B := 1 + (d:ℝ)*H^2 + H
  let D := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)*B^r
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hHB : H ≤ B := by dsimp [B]; linarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg H)]
  have hA : ∀ a b, |(A a b : ℝ)| ≤ B := by
    intro a b
    apply (v2131_gram_entry_bound S H (by linarith) hS a b).trans
    dsimp [B]
    linarith
  have hDb : |(A.det : ℝ)| ≤ D := by
    have hh := v20_matrix_det_bound (fun a b => (A a b : ℝ)) B hA
    rw [Int.cast_det]
    exact hh
  let b : Fin r → ℤ := fun a => S a j
  let n := A.adjugate.mulVec b
  have hc := v21_adjugate_cramer A b c h
  have hn : ∀ a, |(n a : ℝ)| ≤ D := by
    intro a
    have he := v22_cramer_from_system A b c h a
    rw [hc a] at he
    rw [show (n a : ℝ) = ((A.adjugate.mulVec b) a : ℝ) by rfl, he]
    exact v22_cramer_numerator_bound (fun i k => (A i k : ℝ))
      (fun i => (b i : ℝ)) B a hA (fun i => (hS i j).trans hHB)
  refine ⟨fun i => ∑ a, S a i*n a, v20_nonzero_integer_abs_cast _ hdet, hDb, ?_⟩
  intro i
  constructor
  · push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (A.det : ℝ)*((S a i : ℝ)*c a) = (S a i : ℝ)*(n a : ℝ)
    rw [← hc a]
    ring
  · push_cast
    calc
      _ ≤ ∑ a : Fin r, |(S a i : ℝ)*(n a : ℝ)| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin r))
          (fun a => (S a i : ℝ)*(n a : ℝ))
      _ ≤ ∑ _a : Fin r, H*D := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul (hS a i) (hn a) (abs_nonneg _) (by linarith)
      _ = H*(r:ℝ)*D := by simp [nsmul_eq_mul]; ring

/-- A solution of the normal equations yields the exact orthogonality of
its residual to every selected row. This is the linear algebra of Ps. -/
theorem v2131_normal_residual {r d : ℕ}
    (S : Matrix (Fin r) (Fin d) ℤ) (x : Fin d → ℝ) (c : Fin r → ℝ)
    (h : ∀ i, (∑ a, (v2131Gram S i a : ℝ)*c a) = ∑ j, (S i j : ℝ)*x j) :
    ∀ i, (∑ j, (S i j : ℝ)*(x j-∑ a, (S a j : ℝ)*c a)) = 0 := by
  intro i
  have he : (∑ j, (S i j : ℝ)*(∑ a, (S a j : ℝ)*c a)) =
      ∑ a, (v2131Gram S i a : ℝ)*c a := by
    simp only [v2131Gram, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp only [mul_sub, Finset.sum_sub_distrib, he, h i, sub_self]

/-- Construct the real normal-equation solution directly from the integer
adjugate. The nonzero determinant is the only invertibility premise. -/
theorem v2131_integer_system_solution {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (b : Fin r → ℝ) (hdet : A.det ≠ 0) :
    ∃ c : Fin r → ℝ, ∀ i, (∑ j, (A i j : ℝ)*c j) = b i := by
  classical
  have hd : (A.det : ℝ) ≠ 0 := by exact_mod_cast hdet
  let c : Fin r → ℝ := fun j => (∑ k, (A.adjugate j k : ℝ)*b k)/(A.det : ℝ)
  refine ⟨c, ?_⟩
  intro i
  have hadj : A * A.adjugate = A.det • (1 : Matrix (Fin r) (Fin r) ℤ) := Matrix.mul_adjugate A
  have hentry (k : Fin r) : (∑ j, (A i j : ℝ)*(A.adjugate j k : ℝ)) =
      if i = k then (A.det : ℝ) else 0 := by
    have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℤ => M i k) hadj
    simp [Matrix.mul_apply, Matrix.one_apply] at h
    by_cases hik : i = k <;> simp [hik] at h ⊢ <;> exact_mod_cast h
  have hsum : (∑ j, (A i j : ℝ)*(∑ k, (A.adjugate j k : ℝ)*b k)) = (A.det : ℝ)*b i := by
    calc
      _ = ∑ k, (∑ j, (A i j : ℝ)*(A.adjugate j k : ℝ))*b k := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = _ := by simp [hentry, ite_mul]
  calc
    _ = (∑ j, (A i j : ℝ)*(∑ k, (A.adjugate j k : ℝ)*b k))/(A.det : ℝ) := by
      simp only [c, mul_div_assoc, Finset.sum_div]
    _ = _ := by rw [hsum]; field_simp

/-- Projection columns now have constructed normal-equation coefficients,
not coefficients supplied as additional data. -/
theorem v2131_construct_rational_projector {r d : ℕ}
    (S : Matrix (Fin r) (Fin d) ℤ) (H : ℝ) (hH : 1 ≤ H)
    (hS : ∀ i j, |(S i j : ℝ)| ≤ H) (hdet : (v2131Gram S).det ≠ 0) :
    ∃ c : Fin d → Fin r → ℝ, ∃ N : Fin d → Fin d → ℤ,
      (∀ j i, (∑ a, (v2131Gram S i a : ℝ)*c j a) = (S i j : ℝ)) ∧
      (∀ j i, ((v2131Gram S).det : ℝ)*(∑ a, (S a i : ℝ)*c j a) = (N j i : ℝ)) ∧
      (∀ j i, |(N j i : ℝ)| ≤ H*(r:ℝ)*
        ((Fintype.card (Equiv.Perm (Fin r)) : ℝ)*(1+(d:ℝ)*H^2+H)^r)) := by
  classical
  choose c hc using fun j : Fin d => v2131_integer_system_solution
    (v2131Gram S) (fun i => (S i j : ℝ)) hdet
  have hheight (j : Fin d) := v2131_projector_column_height S j (c j) H hH hS hdet (hc j)
  have hex (j : Fin d) : ∃ N : Fin d → ℤ, ∀ i,
      ((v2131Gram S).det : ℝ)*(∑ a, (S a i : ℝ)*c j a) = (N i : ℝ) ∧
      |(N i : ℝ)| ≤ H*(r:ℝ)*
        ((Fintype.card (Equiv.Perm (Fin r)) : ℝ)*(1+(d:ℝ)*H^2+H)^r) := by
    obtain ⟨N, _, _, hN⟩ := hheight j
    exact ⟨N,hN⟩
  choose N hN using hex
  exact ⟨c,N,hc,fun j i => (hN j i).1,fun j i => (hN j i).2⟩

/-- A bounded real right-hand side has a bounded solution, with the
same determinant budget used for the rational projector. -/
theorem v2131_bounded_system_solution {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (B T : ℝ) (hB : 1 ≤ B) (hT : 0 ≤ T) (hdet : A.det ≠ 0)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B) (b : Fin r → ℝ) (hb : ∀ i, |b i| ≤ T) :
    ∃ c : Fin r → ℝ, (∀ i, (∑ j, (A i j : ℝ)*c j) = b i) ∧
      ∀ i, |c i| ≤ (r:ℝ)*((Fintype.card (Equiv.Perm (Fin r)) : ℝ)*B^r)*T := by
  classical
  let D := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)*B^r
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd := v20_nonzero_integer_abs_cast A.det hdet
  have hadjBound (i j : Fin r) : |(A.adjugate i j : ℝ)| ≤ D := by
    let e : Fin r → ℤ := fun k => if k = j then 1 else 0
    obtain ⟨x,hx⟩ := v2131_integer_system_solution A (fun k => (e k : ℝ)) hdet
    have hc := v21_adjugate_cramer A e x hx i
    have he : A.adjugate.mulVec e i = A.adjugate i j := by
      simp [Matrix.mulVec,dotProduct,e,mul_ite]
    rw [he] at hc
    have ht := v22_cramer_from_system A e x hx i
    rw [hc] at ht
    rw [ht]
    apply v22_cramer_numerator_bound (fun k l => (A k l : ℝ)) (fun k => (e k : ℝ)) B i hA
    intro k
    by_cases hk : k = j <;> simp [e,hk] <;> linarith
  choose x hx using fun j : Fin r => v2131_integer_system_solution A
    (fun k => if k = j then (1:ℝ) else 0) hdet
  let c : Fin r → ℝ := fun i => ∑ j, x j i*b j
  refine ⟨c,?_,?_⟩
  · intro i
    calc
      _ = ∑ j, (∑ k, (A i k : ℝ)*x j k)*b j := by
        simp only [c,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        exact Finset.sum_comm
      _ = _ := by simp [hx,ite_mul]
  · intro i
    have hxB (j : Fin r) : |x j i| ≤ D := by
      let e : Fin r → ℤ := fun k => if k = j then 1 else 0
      have heq : ∀ k, (∑ l, (A k l : ℝ)*x j l) = (e k : ℝ) := by
        intro k
        rw [hx j k]
        by_cases hk : k = j <;> simp [e,hk]
      have hcr := v21_adjugate_cramer A e (x j) heq i
      have he : A.adjugate.mulVec e i = A.adjugate i j := by
        simp [Matrix.mulVec,dotProduct,e,mul_ite]
      rw [he] at hcr
      have hh := mul_le_mul_of_nonneg_right hd (abs_nonneg (x j i))
      rw [one_mul,← abs_mul,hcr] at hh
      exact hh.trans (hadjBound i j)
    calc
      |c i| ≤ ∑ j, |x j i*b j| := by
        simpa only [c,Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin r))
          (fun j => x j i*b j)
      _ ≤ ∑ _j : Fin r, D*T := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hxB j) (hb j) (abs_nonneg _) hD
      _ = _ := by simp [nsmul_eq_mul,D]; ring

/-- The slow image of a horizontal column is controlled by the polar
pairings S V, without any bound on V itself. -/
theorem v2131_slow_image_bound {r d : ℕ} (S : Matrix (Fin r) (Fin d) ℤ)
    (v : Fin d → ℝ) (H T : ℝ) (hH : 1 ≤ H) (hT : 0 ≤ T)
    (hS : ∀ i j, |(S i j : ℝ)| ≤ H) (hdet : (v2131Gram S).det ≠ 0)
    (hv : ∀ i, |∑ j, (S i j : ℝ)*v j| ≤ T) :
    ∃ c : Fin r → ℝ,
      (∀ i, (∑ a, (v2131Gram S i a : ℝ)*c a) = ∑ j, (S i j : ℝ)*v j) ∧
      (∀ i, |∑ a, (S a i : ℝ)*c a| ≤ (r:ℝ)^2*H*
        ((Fintype.card (Equiv.Perm (Fin r)) : ℝ)*(1+(d:ℝ)*H^2+H)^r)*T) := by
  let B := 1+(d:ℝ)*H^2+H
  let D := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)*B^r
  have hB : 1 ≤ B := by dsimp [B]; linarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg H)]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG (i j : Fin r) : |(v2131Gram S i j : ℝ)| ≤ B := by
    apply (v2131_gram_entry_bound S H (by linarith) hS i j).trans
    dsimp [B]
    linarith
  obtain ⟨c,hc,hcb⟩ := v2131_bounded_system_solution (v2131Gram S) B T hB hT hdet hG
    (fun i => ∑ j, (S i j : ℝ)*v j) hv
  refine ⟨c,hc,?_⟩
  intro i
  calc
    _ ≤ ∑ a : Fin r, |(S a i : ℝ)*c a| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin r))
        (fun a => (S a i : ℝ)*c a)
    _ ≤ ∑ _a : Fin r, H*((r:ℝ)*D*T) := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul (hS a i) (hcb a) (abs_nonneg _) (by linarith)
    _ = _ := by simp [nsmul_eq_mul,D,B]; ring

end OpenAI086

namespace OpenAI086
open scoped BigOperators

/-- V235.1: extract the individual transference bounds from the two
Minkowski product estimates and the lower volume-product estimate.
The opposite dual indexing is already built into `mu`. The geometric
Minkowski and volume premises are deliberately explicit. -/
theorem v2351_transference_products {d : ℕ} (lam mu : Fin d → ℝ)
    (v w A B : ℝ) (hv : 0 < v) (hw : 0 < w)
    (hA : 0 ≤ A) (hB : 0 < B)
    (hl : 0 ≤ ∏ i, lam i) (hm : 0 ≤ ∏ i, mu i)
    (hL : (∏ i, lam i) * v ≤ A)
    (hM : (∏ i, mu i) * w ≤ A) (hvol : B ≤ v*w)
    (hopp : ∀ i, 1 ≤ lam i * mu i) :
    ∀ i, lam i * mu i ≤ A^2/B := by
  intro i
  apply v112_product_to_individual (fun j => lam j * mu j) (A^2/B) hopp
  rw [Finset.prod_mul_distrib]
  apply (le_div_iff₀ hB).mpr
  calc
    _ ≤ ((∏ j, lam j) * (∏ j, mu j)) * (v*w) :=
      mul_le_mul_of_nonneg_left hvol (mul_nonneg hl hm)
    _ = ((∏ j, lam j)*v)*((∏ j, mu j)*w) := by ring
    _ ≤ A*A := mul_le_mul hL hM (mul_nonneg hm hw.le) hA
    _ = A^2 := by ring

/-- A gap in the primal minima forces the corresponding dual minimum
below the polar radius used in the manuscript. -/
theorem v2351_dual_gap (lam mu L b K : ℝ) (hL : 0 < L)
    (hb : 0 < b) (hmu : 0 ≤ mu) (hgap : L*b < lam)
    (htr : lam*mu ≤ K) : mu ≤ K/(L*b) := by
  apply (le_div_iff₀ (mul_pos hL hb)).mpr
  calc
    mu*(L*b) ≤ mu*lam := mul_le_mul_of_nonneg_left hgap.le hmu
    _ = lam*mu := by ring
    _ ≤ K := htr

/-- Actual integer lattice pairings vanish throughout a primal/dual
pair of short-return families if their polar bound is below one. -/
theorem v2351_short_dual_rows {r s d : ℕ}
    (S : Matrix (Fin r) (Fin d) ℤ) (N : Fin s → Fin d → ℤ)
    (b K L : ℝ) (hb : 0 < b) (hL : 0 < L) (hKL : K < L)
    (hpair : ∀ i j, |∑ a, (S i a : ℝ)*(N j a : ℝ)| ≤ b*(K/(L*b))) :
    ∀ i j, ∑ a, (S i a : ℝ)*(N j a : ℝ) = 0 := by
  intro i j
  apply v2131_polar_annihilation (S i) (N j)
  have he : b*(K/(L*b)) = K/L := by
    field_simp [hb.ne', hL.ne'] <;> ring
  have h := hpair i j
  rw [he] at h
  exact h.trans_lt ((div_lt_iff₀ hL).mpr (by simpa using hKL))

end OpenAI086

namespace OpenAI086

/-- The two inscribed cross-polytopes of reciprocal determinants give
this volume-product lower bound, once their geometric volume formulas
and containment estimates have been established. -/
theorem v2351_cross_volume_product (v w a det : ℝ) (ha : 0 ≤ a)
    (hd : 0 < det) (hv : a*det ≤ v) (hw : a/det ≤ w) :
    a^2 ≤ v*w := by
  have he : a*det*(a/det) = a^2 := by field_simp [hd.ne'] <;> ring
  rw [← he]
  exact mul_le_mul hv hw (div_nonneg ha hd.le) ((mul_nonneg ha hd.le).trans hv)

end OpenAI086
