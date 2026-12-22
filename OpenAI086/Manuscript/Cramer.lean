import Mathlib

/-!
# Quantitative Cramer rule for vectors of bounded height

Used on p. 14 (Lemma 3.5), p. 66 (choice of `C_*`) and p. 68 (Lemma 8.2).  A vector of
height at most `H` in the rational span of a set of vectors of height at most `H` is a
combination of at most `d` of them, with coefficients and a common denominator at most
`cst d H`.  The manuscript chooses a nonsingular minor; here the Gram matrix of the
cleared integer vectors is used instead, so no minor has to be selected.
-/

namespace OpenAI086.Manuscript.Cramer

open Finset
open scoped Classical

noncomputable section

/-- `x` is a quotient of integers of size at most `H`. -/
def BH (H : ℕ) (x : ℚ) : Prop :=
  ∃ (p : ℤ) (q : ℕ), 0 < q ∧ q ≤ H ∧ |p| ≤ (H : ℤ) ∧ x = (p : ℚ) / (q : ℚ)

/-- A reduced fraction of height at most `H` satisfies `BH H`. -/
theorem BH.of_height {H : ℕ} {x : ℚ} (h1 : |x.num| ≤ (H : ℤ)) (h2 : x.den ≤ H) : BH H x :=
  ⟨x.num, x.den, x.den_pos, h2, h1, (Rat.num_div_den x).symm⟩

theorem BH.mono {H H' : ℕ} (h : H ≤ H') {x : ℚ} (hx : BH H x) : BH H' x := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := hx
  have h' : (H : ℤ) ≤ (H' : ℤ) := by exact_mod_cast h
  exact ⟨p, q, h1, h2.trans h, h3.trans h', h4⟩

variable {I : Type*} [Fintype I]

/-- A rational vector of height at most `H`. -/
def VH (H : ℕ) (v : I → ℚ) : Prop := ∀ i, BH H (v i)

/-- Clearing denominators. -/
theorem clear_denoms {H : ℕ} {v : I → ℚ} (hv : VH H v) :
    ∃ (D : ℕ) (w : I → ℤ), 0 < D ∧ D ≤ H ^ Fintype.card I ∧
      (∀ i, (D : ℚ) * v i = (w i : ℚ)) ∧ ∀ i, |w i| ≤ (H : ℤ) ^ Fintype.card I := by
  choose p q hq0 hqH hpH hpq using hv
  refine ⟨∏ i, q i, fun i => p i * ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ),
    prod_pos fun i _ => hq0 i, ?_, ?_, ?_⟩
  · have h := prod_le_pow_card univ q H fun i _ => hqH i
    rwa [card_univ] at h
  · intro i
    have h1 : (∏ j ∈ univ.erase i, q j) * q i = ∏ j, q j :=
      prod_erase_mul univ q (mem_univ i)
    have hqi : (q i : ℚ) ≠ 0 := by exact_mod_cast (hq0 i).ne'
    have h2 : ((∏ j, q j : ℕ) : ℚ) = ((∏ j ∈ univ.erase i, q j : ℕ) : ℚ) * (q i : ℚ) := by
      exact_mod_cast h1.symm
    show ((∏ j, q j : ℕ) : ℚ) * v i = ((p i * ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ) : ℤ) : ℚ)
    have h3 : (q i : ℚ) * ((p i : ℚ) / (q i : ℚ)) = (p i : ℚ) := by field_simp
    rw [h2, hpq i, Int.cast_mul, Int.cast_natCast, mul_assoc, h3]
    exact mul_comm _ _
  · intro i
    have h1 : ∏ j ∈ univ.erase i, q j ≤ H ^ (Fintype.card I - 1) := by
      have h := prod_le_pow_card (univ.erase i) q H fun i _ => hqH i
      rwa [card_erase_of_mem (mem_univ i), card_univ] at h
    have h2 : ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ) ≤ (H : ℤ) ^ (Fintype.card I - 1) := by
      exact_mod_cast h1
    have h3 : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    have h4 : (0 : ℤ) ≤ ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ) := Int.natCast_nonneg _
    have h5 : (0 : ℤ) ≤ (H : ℤ) := Int.natCast_nonneg _
    calc |p i * ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ)|
        = |p i| * ((∏ j ∈ univ.erase i, q j : ℕ) : ℤ) := by rw [abs_mul, abs_of_nonneg h4]
      _ ≤ (H : ℤ) * (H : ℤ) ^ (Fintype.card I - 1) := mul_le_mul (hpH i) h2 h4 h5
      _ = (H : ℤ) ^ (Fintype.card I - 1 + 1) := by rw [pow_succ]; ring
      _ = (H : ℤ) ^ Fintype.card I := by rw [Nat.sub_add_cancel h3]

/-! ### The Gram matrix -/

/-- The Gram system of independent rational vectors has no kernel. -/
theorem gram_inj {n : ℕ} (v : Fin n → I → ℚ) (hli : LinearIndependent ℚ v) (x : Fin n → ℚ)
    (h : ∀ j, ∑ i, v j i * ∑ k, x k * v k i = 0) : ∀ j, x j = 0 := by
  have h1 : ∑ i, (∑ k, x k * v k i) * (∑ k, x k * v k i) = 0 := by
    calc ∑ i, (∑ k, x k * v k i) * (∑ k, x k * v k i)
        = ∑ i, ∑ j, x j * (v j i * ∑ k, x k * v k i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, x j * (v j i * ∑ k, x k * v k i) := sum_comm
      _ = ∑ j, x j * ∑ i, v j i * ∑ k, x k * v k i :=
          sum_congr rfl fun j _ => (mul_sum _ _ _).symm
      _ = 0 := sum_eq_zero fun j _ => by rw [h j, mul_zero]
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (∑ k, x k * v k i)).mp h1
  have h3 : ∑ k, x k • v k = 0 := by
    funext i
    rw [Finset.sum_apply]
    show ∑ k, x k * v k i = 0
    exact mul_self_eq_zero.mp (h2 i (mem_univ i))
  exact Fintype.linearIndependent_iff.mp hli x h3

/-- The integer Gram matrix. -/
def gram {n : ℕ} (w : Fin n → I → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j k => ∑ i, w j i * w k i

theorem gram_mulVec {n : ℕ} (w : Fin n → I → ℤ) (x : Fin n → ℤ) (j : Fin n) :
    (gram w).mulVec x j = ∑ i, w j i * ∑ k, x k * w k i := by
  show ∑ k, (∑ i, w j i * w k i) * x k = _
  calc ∑ k, (∑ i, w j i * w k i) * x k = ∑ k, ∑ i, w j i * w k i * x k :=
        sum_congr rfl fun k _ => sum_mul _ _ _
    _ = ∑ i, ∑ k, w j i * w k i * x k := sum_comm
    _ = ∑ i, w j i * ∑ k, x k * w k i := by
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring

theorem gram_det_ne {n : ℕ} (w : Fin n → I → ℤ)
    (hli : LinearIndependent ℚ fun j i => (w j i : ℚ)) : (gram w).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hGx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hx
  have h := gram_inj (fun j i => (w j i : ℚ)) hli (fun k => (x k : ℚ)) (by
    intro j
    have h1 : ∑ i, w j i * ∑ k, x k * w k i = 0 := by
      have h2 := congrFun hGx j
      rw [gram_mulVec] at h2
      exact h2
    exact_mod_cast h1)
  funext j
  have h1 := h j
  show x j = 0
  exact_mod_cast h1

/-- Entries of the Gram system are at most `d B²`. -/
theorem pairing_bound {B : ℤ} (hB : 0 ≤ B) {x y : I → ℤ} (hx : ∀ i, |x i| ≤ B)
    (hy : ∀ i, |y i| ≤ B) : |∑ i, x i * y i| ≤ (Fintype.card I : ℤ) * (B * B) := by
  calc |∑ i, x i * y i| ≤ ∑ i, |x i * y i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, B * B := sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hB
    _ = (Fintype.card I : ℤ) * (B * B) := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem det_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {E : ℤ} (h : ∀ i j, |A i j| ≤ E) :
    |A.det| ≤ (n.factorial : ℤ) * E ^ n := by
  have h1 := Matrix.det_le (A := A) (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)) (x := E) h
  rw [Fintype.card_fin, nsmul_eq_mul] at h1
  exact h1

/-- Cramer's rule for integer vectors. -/
theorem integer_cramer {n : ℕ} (w : Fin n → I → ℤ)
    (hli : LinearIndependent ℚ fun j i => (w j i : ℚ)) {B : ℤ} (hB : 0 ≤ B)
    (hw : ∀ j i, |w j i| ≤ B) (u : I → ℤ) (hu : ∀ i, |u i| ≤ B) (x : Fin n → ℚ)
    (hx : ∀ i, ∑ j, x j * (w j i : ℚ) = (u i : ℚ)) :
    ∃ (Δ : ℤ) (y : Fin n → ℤ), Δ ≠ 0 ∧ (∀ j, (Δ : ℚ) * x j = (y j : ℚ)) ∧
      |Δ| ≤ (n.factorial : ℤ) * ((Fintype.card I : ℤ) * (B * B)) ^ n ∧
      ∀ j, |y j| ≤ (n.factorial : ℤ) * ((Fintype.card I : ℤ) * (B * B)) ^ n := by
  have hG : ∀ j k, |gram w j k| ≤ (Fintype.card I : ℤ) * (B * B) :=
    fun j k => pairing_bound hB (hw j) (hw k)
  let ρ : Fin n → ℤ := fun k => ∑ i, w k i * u i
  have hρ : ∀ k, |ρ k| ≤ (Fintype.card I : ℤ) * (B * B) := fun k => pairing_bound hB (hw k) hu
  refine ⟨(gram w).det, Matrix.cramer (gram w) ρ, gram_det_ne w hli, ?_, det_bound hG, ?_⟩
  · have hy : ∀ j, ∑ i, w j i * ∑ k, Matrix.cramer (gram w) ρ k * w k i =
        (gram w).det * ρ j := by
      intro j
      have h := congrFun (Matrix.mulVec_cramer (gram w) ρ) j
      rw [gram_mulVec] at h
      exact h
    have hz := gram_inj (fun j i => (w j i : ℚ)) hli
      (fun k => ((gram w).det : ℚ) * x k - (Matrix.cramer (gram w) ρ k : ℚ)) (by
        intro j
        have h1 : ∀ i, ∑ k, (((gram w).det : ℚ) * x k - (Matrix.cramer (gram w) ρ k : ℚ)) *
            (w k i : ℚ) = ((gram w).det : ℚ) * (u i : ℚ) -
              ∑ k, (Matrix.cramer (gram w) ρ k : ℚ) * (w k i : ℚ) := by
          intro i
          rw [← hx i, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun k _ => by ring
        have h2 : ∑ i, (w j i : ℚ) * ∑ k, (Matrix.cramer (gram w) ρ k : ℚ) * (w k i : ℚ) =
            ((gram w).det : ℚ) * ∑ i, (w j i : ℚ) * (u i : ℚ) := by
          have h : ∑ i, w j i * ∑ k, Matrix.cramer (gram w) ρ k * w k i =
              (gram w).det * ∑ i, w j i * u i := hy j
          exact_mod_cast h
        calc ∑ i, (w j i : ℚ) * ∑ k, (((gram w).det : ℚ) * x k -
                (Matrix.cramer (gram w) ρ k : ℚ)) * (w k i : ℚ)
            = ∑ i, (((gram w).det : ℚ) * ((w j i : ℚ) * (u i : ℚ)) -
                (w j i : ℚ) * ∑ k, (Matrix.cramer (gram w) ρ k : ℚ) * (w k i : ℚ)) := by
              refine sum_congr rfl fun i _ => ?_
              rw [h1 i]
              ring
          _ = 0 := by rw [sum_sub_distrib, h2, ← mul_sum, sub_self])
    intro j
    exact sub_eq_zero.mp (hz j)
  · intro j
    rw [Matrix.cramer_apply]
    refine det_bound fun i k => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hρ i
    · exact hG i k

/-! ### Bounded coefficients in a rational span -/

/-- The constant in dimension `d` and height `H`. -/
def cst (d H : ℕ) : ℕ :=
  H ^ d * (H ^ d * (d.factorial * ((d + 1) * (H ^ d * H ^ d)) ^ d))

/-- **Quantitative Cramer rule.**  `φ` gives the coordinates of the ambient space `V`. -/
theorem bounded_combination {V : Type*} [AddCommGroup V] [Module ℚ V]
    (φ : V →ₗ[ℚ] (I → ℚ)) (hφ : Function.Injective φ) {H : ℕ} (hH : 1 ≤ H) (S : Set V)
    (hS : ∀ v ∈ S, VH H (φ v)) {a : V} (ha : VH H (φ a)) (haS : a ∈ Submodule.span ℚ S) :
    ∃ (n : ℕ) (v : Fin n → V) (b : Fin n → ℚ) (q : ℕ) (c : Fin n → ℤ),
      n ≤ Fintype.card I ∧ (∀ j, v j ∈ S) ∧ (∑ j, b j • v j) = a ∧ 0 < q ∧
      q ≤ cst (Fintype.card I) H ∧ (∀ j, (q : ℚ) * b j = (c j : ℚ)) ∧
      ∀ j, |b j| ≤ (cst (Fintype.card I) H : ℚ) := by
  haveI : Module.Finite ℚ V := Module.Finite.of_injective φ hφ
  obtain ⟨s, hsS, hspan, hli⟩ := exists_linearIndependent ℚ S
  have hfin : s.Finite := hli.setFinite
  lift s to Finset V using hfin
  rw [← hspan] at haS
  obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp haS
  -- enumerate the independent subset
  let e := s.equivFin
  let v : Fin s.card → V := fun j => ((e.symm j : s) : V)
  have hvli : LinearIndependent ℚ v := 
    hli.comp (fun j => ⟨((e.symm j : s) : V), Finset.mem_coe.mpr (e.symm j).2⟩) (by
      intro j k hjk
      exact e.symm.injective (Subtype.ext (congrArg (fun x => (x : V)) hjk)))
  have hvS : ∀ j, v j ∈ S := fun j => hsS (Finset.mem_coe.mpr (e.symm j).2)
  have hsum : ∑ j, f (v j) • v j = a := by
    have h1 : ∑ j, f (v j) • v j = ∑ x : s, f (x : V) • (x : V) :=
      Equiv.sum_comp e.symm fun x : s => f (x : V) • (x : V)
    rw [h1, Finset.sum_coe_sort s fun x => f x • x]
    exact hf
  have hφli : LinearIndependent ℚ fun j => φ (v j) :=
    hvli.map' φ (LinearMap.ker_eq_bot.mpr hφ)
  have hn : s.card ≤ Fintype.card I := by
    have h := hφli.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h
  -- clear denominators
  have hcl := fun j => clear_denoms (hS (v j) (hvS j))
  choose D w hD0 hDH hDw hwH using hcl
  obtain ⟨Da, u, hDa0, hDaH, hDau, huH⟩ := clear_denoms ha
  have hD0' : ∀ j, (D j : ℚ) ≠ 0 := fun j => by exact_mod_cast (hD0 j).ne'
  have hwli : LinearIndependent ℚ fun j i => (w j i : ℚ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := Fintype.linearIndependent_iff.mp hφli (fun j => g j * (D j : ℚ)) (by
      rw [← hg]
      refine sum_congr rfl fun j _ => ?_
      funext i
      show g j * (D j : ℚ) * φ (v j) i = g j * (w j i : ℚ)
      rw [← hDw j i, mul_assoc]) j
    exact (mul_eq_zero.mp h1).resolve_right (hD0' j)
  have hB0 : (0 : ℤ) ≤ (H : ℤ) ^ Fintype.card I := by positivity
  obtain ⟨Δ, y, hΔ0, hΔy, hΔb, hyb⟩ := integer_cramer w hwli hB0 hwH u huH
    (fun j => (Da : ℚ) * f (v j) / (D j : ℚ)) (by
      intro i
      have h1 : φ a i = ∑ j, f (v j) * φ (v j) i := by
        rw [← hsum, map_sum, Finset.sum_apply]
        exact sum_congr rfl fun j _ => congrFun (map_smul φ (f (v j)) (v j)) i
      rw [← hDau i, h1, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← hDw j i, div_mul_eq_mul_div, div_eq_iff (hD0' j)]
      ring)
  -- a uniform bound for the two determinants
  have hFnat : s.card.factorial * (Fintype.card I * (H ^ Fintype.card I * H ^ Fintype.card I)) ^
      s.card ≤ (Fintype.card I).factorial *
        ((Fintype.card I + 1) * (H ^ Fintype.card I * H ^ Fintype.card I)) ^ Fintype.card I := by
    have hHd : 1 ≤ H ^ Fintype.card I := Nat.one_le_pow _ _ hH
    have h1 : 1 ≤ (Fintype.card I + 1) * (H ^ Fintype.card I * H ^ Fintype.card I) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hHd hHd)
    refine Nat.mul_le_mul (Nat.factorial_le hn) ?_
    calc (Fintype.card I * (H ^ Fintype.card I * H ^ Fintype.card I)) ^ s.card
        ≤ ((Fintype.card I + 1) * (H ^ Fintype.card I * H ^ Fintype.card I)) ^ s.card :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
      _ ≤ _ := Nat.pow_le_pow_right h1 hn
  set Fb : ℕ := (Fintype.card I).factorial *
    ((Fintype.card I + 1) * (H ^ Fintype.card I * H ^ Fintype.card I)) ^ Fintype.card I with hFb
  have hFint : ((s.card.factorial : ℕ) : ℤ) *
      ((Fintype.card I : ℤ) * ((H : ℤ) ^ Fintype.card I * (H : ℤ) ^ Fintype.card I)) ^ s.card ≤
        (Fb : ℤ) := by exact_mod_cast hFnat
  have hHd : 1 ≤ H ^ Fintype.card I := Nat.one_le_pow _ _ hH
  have hcst : cst (Fintype.card I) H = H ^ Fintype.card I * (H ^ Fintype.card I * Fb) := rfl
  have hΔn : Δ.natAbs ≤ Fb := by
    have h := hΔb.trans hFint
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hyn : ∀ j, (y j).natAbs ≤ Fb := by
    intro j
    have h := (hyb j).trans hFint
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hΔpos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ0
  -- the sign of the determinant
  obtain ⟨σ, hσ, hσΔ⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ((Δ.natAbs : ℕ) : ℤ) = σ * Δ := by
    rcases Int.natAbs_eq Δ with h | h
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  have hσabs : |σ| = 1 := by
    rcases hσ with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  have hqb : ∀ j, ((Δ.natAbs * Da : ℕ) : ℚ) * f (v j) = ((σ * ((D j : ℤ) * y j) : ℤ) : ℚ) := by
    intro j
    have h1 : ((Δ.natAbs : ℕ) : ℚ) = (σ : ℚ) * (Δ : ℚ) := by exact_mod_cast hσΔ
    have h2 : (Δ : ℚ) * ((Da : ℚ) * f (v j)) = (D j : ℚ) * (y j : ℚ) := by
      have h3 : (Δ : ℚ) * ((Da : ℚ) * f (v j) / (D j : ℚ)) = (y j : ℚ) := hΔy j
      have h4 := hD0' j
      rw [← h3]
      field_simp
    rw [Nat.cast_mul, h1, Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← h2]
    ring
  have hqpos : 0 < Δ.natAbs * Da := Nat.mul_pos hΔpos hDa0
  refine ⟨s.card, v, fun j => f (v j), Δ.natAbs * Da, fun j => σ * ((D j : ℤ) * y j),
    hn, hvS, hsum, hqpos, ?_, hqb, ?_⟩
  · rw [hcst]
    calc Δ.natAbs * Da ≤ Fb * H ^ Fintype.card I := Nat.mul_le_mul hΔn hDaH
      _ = 1 * (H ^ Fintype.card I * Fb) := by ring
      _ ≤ H ^ Fintype.card I * (H ^ Fintype.card I * Fb) := Nat.mul_le_mul_right _ hHd
  · intro j
    have hq1 : (1 : ℚ) ≤ ((Δ.natAbs * Da : ℕ) : ℚ) := by exact_mod_cast hqpos
    have h1 : |f (v j)| ≤ |((Δ.natAbs * Da : ℕ) : ℚ) * f (v j)| := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℚ) ≤ ((Δ.natAbs * Da : ℕ) : ℚ))]
      exact le_mul_of_one_le_left (abs_nonneg _) hq1
    have h2 : |σ * ((D j : ℤ) * y j)| = ((D j * (y j).natAbs : ℕ) : ℤ) := by
      rw [abs_mul, hσabs, one_mul, abs_mul, Int.abs_eq_natAbs (y j), Nat.cast_mul,
        abs_of_nonneg (Int.natCast_nonneg (D j))]
    have h3 : D j * (y j).natAbs ≤ cst (Fintype.card I) H := by
      rw [hcst]
      calc D j * (y j).natAbs ≤ H ^ Fintype.card I * Fb := Nat.mul_le_mul (hDH j) (hyn j)
        _ = 1 * (H ^ Fintype.card I * Fb) := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hHd
    have h4 : |((σ * ((D j : ℤ) * y j) : ℤ) : ℚ)| = ((D j * (y j).natAbs : ℕ) : ℚ) := by
      rw [← Int.cast_abs, h2, Int.cast_natCast]
    show |f (v j)| ≤ _
    rw [hqb j, h4] at h1
    exact h1.trans (by exact_mod_cast h3)

theorem one_le_cst (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : 1 ≤ cst d H := by
  have h1 : 1 ≤ H ^ d := Nat.one_le_pow _ _ hH
  have h2 : 1 ≤ ((d + 1) * (H ^ d * H ^ d)) ^ d :=
    Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos h1 h1))
  exact Nat.mul_pos h1 (Nat.mul_pos h1 (Nat.mul_pos (Nat.factorial_pos d) h2))

end

end OpenAI086.Manuscript.Cramer

#print axioms OpenAI086.Manuscript.Cramer.bounded_combination
