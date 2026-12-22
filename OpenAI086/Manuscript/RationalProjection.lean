import OpenAI086.Manuscript.Cramer

/-!
# Orthogonal projections onto rational subspaces, with heights

The determinant step used in Lemma 6.2 (p. 41) and in Lemma 4.3 (p. 18).  For a rational
matrix `S` with entries of height at most `H`, `span_projection` gives the orthogonal
projection `Q` onto its row space: its height is at most `projK d H`, and a real vector on
which all rows are at most `e` has `|Q V| ≤ projK d H * e` (the right-inverse bound).
`log projK` is polynomial in `d` and `log H`.
-/

namespace OpenAI086.Manuscript.Cramer

open Finset Matrix
open scoped Classical

noncomputable section

/-- Height and right-inverse constant in dimension `n` and height `H`. -/
def projK (n H : ℕ) : ℕ :=
  (n + 1) * (n.factorial * ((n + 1) * (H ^ n * H ^ n)) ^ n) * H ^ n

theorem projK_mono {n n' H H' : ℕ} (hn : n ≤ n') (hH : 1 ≤ H) (h : H ≤ H') :
    projK n H ≤ projK n' H' := by
  have h1 : H ^ n ≤ H' ^ n' :=
    (Nat.pow_le_pow_left h n).trans (Nat.pow_le_pow_right (hH.trans h) hn)
  have h2 : 1 ≤ H' ^ n' := Nat.one_le_pow _ _ (hH.trans h)
  have h3 : (n + 1) * (H ^ n * H ^ n) ≤ (n' + 1) * (H' ^ n' * H' ^ n') :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul h1 h1)
  have h4 : 1 ≤ (n' + 1) * (H' ^ n' * H' ^ n') :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos h2 h2)
  have h5 : ((n + 1) * (H ^ n * H ^ n)) ^ n ≤ ((n' + 1) * (H' ^ n' * H' ^ n')) ^ n' :=
    (Nat.pow_le_pow_left h3 n).trans (Nat.pow_le_pow_right h4 hn)
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.factorial_le hn) h5)) h1

theorem one_le_projK (n : ℕ) {H : ℕ} (hH : 1 ≤ H) : 1 ≤ projK n H := by
  have h1 : 1 ≤ H ^ n := Nat.one_le_pow _ _ hH
  have h2 : 1 ≤ ((n + 1) * (H ^ n * H ^ n)) ^ n :=
    Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos h1 h1))
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.factorial_pos n) h2)) h1

/-- **The constant is quasipolynomial**: a power of `Z` polynomial in the dimension. -/
theorem projK_le {n H Z k : ℕ} (hZ : 1 ≤ Z) (hn : n + 1 ≤ Z) (hH : H ≤ Z ^ k) :
    projK n H ≤ Z ^ (1 + n + (1 + 2 * k * n) * n + k * n) := by
  have h1 : H ^ n ≤ Z ^ (k * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hH n
  have h2 : n.factorial ≤ Z ^ n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)
  have h3 : ((n + 1) * (H ^ n * H ^ n)) ^ n ≤ Z ^ ((1 + 2 * k * n) * n) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ n
    calc (n + 1) * (H ^ n * H ^ n) ≤ Z * (Z ^ (k * n) * Z ^ (k * n)) :=
          Nat.mul_le_mul hn (Nat.mul_le_mul h1 h1)
      _ = Z ^ (1 + 2 * k * n) := by ring
  calc projK n H ≤ Z * (Z ^ n * Z ^ ((1 + 2 * k * n) * n)) * Z ^ (k * n) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.mul_le_mul h2 h3)) h1
    _ = Z ^ (1 + n + (1 + 2 * k * n) * n + k * n) := by
        rw [pow_add, pow_add, pow_add, pow_one]
        ring

variable {I m : Type*} [Fintype I] [Fintype m]

/-- **Rational orthogonal projection onto a row space.** -/
theorem span_projection (S : Matrix m I ℚ) {H : ℕ} (hH : 1 ≤ H) (hS : ∀ a i, BH H (S a i)) :
    ∃ (Q : Matrix I I ℚ) (M : Matrix m I ℚ), Qᵀ = Q ∧ Q * Q = Q ∧ S * Q = S ∧ Q = Sᵀ * M ∧
      (∀ i k, BH (projK (Fintype.card I) H) (Q i k)) ∧
      ∀ (V : I → ℝ) (e : ℝ), 0 ≤ e → (∀ a, |∑ i, (S a i : ℝ) * V i| ≤ e) →
        ∀ i, |∑ k, (Q i k : ℝ) * V k| ≤ (projK (Fintype.card I) H : ℝ) * e := by
  -- an independent spanning set of rows
  obtain ⟨t, htS, hspan, hli⟩ := exists_linearIndependent ℚ (Set.range fun a => S a)
  have hfin : t.Finite := hli.setFinite
  lift t to Finset (I → ℚ) using hfin
  let e := t.equivFin
  let v : Fin t.card → (I → ℚ) := fun j => ((e.symm j : t) : I → ℚ)
  have hvli : LinearIndependent ℚ v :=
    hli.comp (fun j => ⟨((e.symm j : t) : I → ℚ), Finset.mem_coe.mpr (e.symm j).2⟩) (by
      intro j k hjk
      exact e.symm.injective (Subtype.ext (congrArg (fun x => (x : I → ℚ)) hjk)))
  have hvS : ∀ j, ∃ a, S a = v j := fun j => htS (Finset.mem_coe.mpr (e.symm j).2)
  choose ro hro using hvS
  have hn : t.card ≤ Fintype.card I := by
    have h := hvli.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h
  -- clear denominators
  have hcl := fun j => clear_denoms (v := v j) (H := H) (fun i => by
    rw [← hro j]
    exact hS (ro j) i)
  choose D w hD0 hDH hDw hwH using hcl
  have hD0' : ∀ j, (D j : ℚ) ≠ 0 := fun j => by exact_mod_cast (hD0 j).ne'
  have hwli : LinearIndependent ℚ fun j i => (w j i : ℚ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := Fintype.linearIndependent_iff.mp hvli (fun j => g j * (D j : ℚ)) (by
      rw [← hg]
      refine sum_congr rfl fun j _ => ?_
      funext i
      show g j * (D j : ℚ) * v j i = g j * (w j i : ℚ)
      rw [← hDw j i, mul_assoc]) j
    exact (mul_eq_zero.mp h1).resolve_right (hD0' j)
  -- every row is a combination of the integer vectors
  have hrow : ∀ a, ∃ g : Fin t.card → ℚ, ∀ i, S a i = ∑ j, g j * (w j i : ℚ) := by
    intro a
    have h1 : S a ∈ Submodule.span ℚ (t : Set (I → ℚ)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨a, rfl⟩
    obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp h1
    refine ⟨fun j => f (v j) / (D j : ℚ), fun i => ?_⟩
    have h2 : ∑ j, f (v j) • v j = S a := by
      have h3 : ∑ j, f (v j) • v j = ∑ x : t, f (x : I → ℚ) • (x : I → ℚ) :=
        Equiv.sum_comp e.symm fun x : t => f (x : I → ℚ) • (x : I → ℚ)
      rw [h3, Finset.sum_coe_sort t fun x => f x • x]
      exact hf
    have h4 : S a i = ∑ j, f (v j) * v j i := by
      rw [← h2, Finset.sum_apply]
      rfl
    rw [h4]
    refine sum_congr rfl fun j _ => ?_
    have h5 := hD0' j
    rw [← hDw j i]
    field_simp
  -- Cramer coefficients of the coordinate vectors
  set Δ : ℤ := (gram w).det with hΔdef
  have hΔ : Δ ≠ 0 := gram_det_ne w hwli
  have hΔq : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ
  let x : I → Fin t.card → ℤ := fun k => Matrix.cramer (gram w) fun l => w l k
  have hx : ∀ l k, ∑ i, w l i * ∑ j, x k j * w j i = Δ * w l k := by
    intro l k
    have h := congrFun (Matrix.mulVec_cramer (gram w) fun l => w l k) l
    rw [gram_mulVec] at h
    exact h
  let q : I → I → ℤ := fun i k => ∑ j, x k j * w j i
  let Q : Matrix I I ℚ := Matrix.of fun i k => (q i k : ℚ) / (Δ : ℚ)
  have hQ : ∀ i k, Q i k = ∑ j, (x k j : ℚ) / (Δ : ℚ) * (w j i : ℚ) := by
    intro i k
    show ((∑ j, x k j * w j i : ℤ) : ℚ) / (Δ : ℚ) = _
    rw [Int.cast_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul]
    ring
  have hwQ : ∀ l k, ∑ i, (w l i : ℚ) * Q i k = (w l k : ℚ) := by
    intro l k
    have h1 : ∑ i, (w l i : ℚ) * (q i k : ℚ) = (Δ : ℚ) * (w l k : ℚ) := by
      have h := hx l k
      exact_mod_cast h
    calc ∑ i, (w l i : ℚ) * Q i k = ∑ i, (w l i : ℚ) * (q i k : ℚ) / (Δ : ℚ) :=
          sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
      _ = (Δ : ℚ) * (w l k : ℚ) / (Δ : ℚ) := by rw [← sum_div, h1]
      _ = (w l k : ℚ) := mul_div_cancel_left₀ _ hΔq
  have hQQ : ∀ k l, ∑ i, Q i k * Q i l = Q l k := by
    intro k l
    calc ∑ i, Q i k * Q i l
        = ∑ i, ∑ j, (x k j : ℚ) / (Δ : ℚ) * ((w j i : ℚ) * Q i l) := by
          refine sum_congr rfl fun i _ => ?_
          rw [hQ i k, sum_mul]
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, (x k j : ℚ) / (Δ : ℚ) * ((w j i : ℚ) * Q i l) := sum_comm
      _ = ∑ j, (x k j : ℚ) / (Δ : ℚ) * (w j l : ℚ) := by
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_sum, hwQ j l]
      _ = Q l k := (hQ l k).symm
  have hsym : ∀ i k, Q i k = Q k i := by
    intro i k
    rw [← hQQ k i, ← hQQ i k]
    exact sum_congr rfl fun j _ => mul_comm _ _
  -- determinant bounds
  set n := Fintype.card I with hndef
  have hHn : 1 ≤ H ^ n := Nat.one_le_pow _ _ hH
  have hB0 : (0 : ℤ) ≤ (H : ℤ) ^ n := by positivity
  set Fb : ℕ := n.factorial * ((n + 1) * (H ^ n * H ^ n)) ^ n with hFb
  have hFbnat : t.card.factorial * (n * (H ^ n * H ^ n)) ^ t.card ≤ Fb := by
    have h1 : 1 ≤ (n + 1) * (H ^ n * H ^ n) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hHn hHn)
    refine Nat.mul_le_mul (Nat.factorial_le hn) ?_
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans
      (Nat.pow_le_pow_right h1 hn)
  have hFint : ((t.card.factorial : ℕ) : ℤ) *
      ((n : ℤ) * ((H : ℤ) ^ n * (H : ℤ) ^ n)) ^ t.card ≤ (Fb : ℤ) := by exact_mod_cast hFbnat
  have hG : ∀ j k, |gram w j k| ≤ (n : ℤ) * ((H : ℤ) ^ n * (H : ℤ) ^ n) :=
    fun j k => pairing_bound hB0 (hwH j) (hwH k)
  have hΔb : |Δ| ≤ (Fb : ℤ) := (det_bound hG).trans hFint
  -- the right-hand sides are entries of `w`, also below `n B²` since `n ≥ 1`
  have hxb : ∀ k j, |x k j| ≤ (Fb : ℤ) := by
    intro k j
    have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨k⟩
    have hent : ∀ l, |w l k| ≤ (n : ℤ) * ((H : ℤ) ^ n * (H : ℤ) ^ n) := by
      intro l
      refine (hwH l k).trans ?_
      have h1 : H ^ n ≤ n * (H ^ n * H ^ n) := by
        calc H ^ n = 1 * (H ^ n * 1) := by ring
          _ ≤ n * (H ^ n * H ^ n) := Nat.mul_le_mul hn1 (Nat.mul_le_mul_left _ hHn)
      exact_mod_cast h1
    have h : |Matrix.cramer (gram w) (fun l => w l k) j| ≤ (t.card.factorial : ℤ) *
        ((n : ℤ) * ((H : ℤ) ^ n * (H : ℤ) ^ n)) ^ t.card := by
      rw [Matrix.cramer_apply]
      refine det_bound fun i l => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      · exact hent i
      · exact hG i l
    exact h.trans hFint
  have hK : projK n H = (n + 1) * Fb * H ^ n := rfl
  have hFb1 : 1 ≤ Fb := by
    have h1 : 1 ≤ ((n + 1) * (H ^ n * H ^ n)) ^ n :=
      Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hHn hHn))
    exact Nat.mul_pos (Nat.factorial_pos n) h1
  have hsumK : (t.card : ℤ) * ((Fb : ℤ) * (H : ℤ) ^ n) ≤ (projK n H : ℤ) := by
    have h1 : t.card * (Fb * H ^ n) ≤ projK n H := by
      rw [hK, mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast h1
  let M : Matrix m I ℚ := Matrix.of fun a k =>
    ∑ j, if ro j = a then (x k j : ℚ) / (Δ : ℚ) * (D j : ℚ) else 0
  refine ⟨Q, M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i k
    show Q k i = Q i k
    exact hsym k i
  · ext i k
    rw [Matrix.mul_apply]
    calc ∑ j, Q i j * Q j k = ∑ j, Q j i * Q j k :=
          sum_congr rfl fun j _ => by rw [hsym i j]
      _ = Q k i := hQQ i k
      _ = Q i k := hsym k i
  · ext a k
    rw [Matrix.mul_apply]
    obtain ⟨g, hg⟩ := hrow a
    calc ∑ i, S a i * Q i k = ∑ i, ∑ j, g j * ((w j i : ℚ) * Q i k) := by
          refine sum_congr rfl fun i _ => ?_
          rw [hg i, sum_mul]
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, g j * ((w j i : ℚ) * Q i k) := sum_comm
      _ = ∑ j, g j * (w j k : ℚ) := by
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_sum, hwQ j k]
      _ = S a k := (hg k).symm
  · ext i k
    rw [Matrix.mul_apply, hQ i k]
    have h1 : ∀ a, Sᵀ i a * M a k =
        ∑ j, if ro j = a then S a i * ((x k j : ℚ) / (Δ : ℚ) * (D j : ℚ)) else 0 := by
      intro a
      show S a i * (∑ j, if ro j = a then (x k j : ℚ) / (Δ : ℚ) * (D j : ℚ) else 0) = _
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      split_ifs
      · rfl
      · exact mul_zero _
    rw [sum_congr rfl fun a _ => h1 a, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, if_pos (mem_univ _), hro j, ← hDw j i]
    ring
  · intro i k
    have h1 : |q i k| ≤ (projK n H : ℤ) := by
      calc |∑ j, x k j * w j i| ≤ ∑ j, |x k j * w j i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin t.card, (Fb : ℤ) * (H : ℤ) ^ n := sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul (hxb k j) (hwH j i) (abs_nonneg _) (Int.natCast_nonneg _)
        _ = (t.card : ℤ) * ((Fb : ℤ) * (H : ℤ) ^ n) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := hsumK
    have h2 : Δ.natAbs ≤ projK n H := by
      have h3 : Δ.natAbs ≤ Fb := by
        rw [Int.abs_eq_natAbs] at hΔb
        exact_mod_cast hΔb
      have h4 : Fb ≤ projK n H := by
        rw [hK]
        calc Fb = 1 * Fb * 1 := by ring
          _ ≤ (n + 1) * Fb * H ^ n := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hHn
      exact h3.trans h4
    -- move the sign of the determinant to the numerator
    rcases le_or_gt 0 Δ with h0 | h0
    · refine ⟨q i k, Δ.natAbs, Int.natAbs_pos.mpr hΔ, h2, h1, ?_⟩
      have h5 : ((Δ.natAbs : ℕ) : ℤ) = Δ := Int.natAbs_of_nonneg h0
      have h6 : ((Δ.natAbs : ℕ) : ℚ) = (Δ : ℚ) := by exact_mod_cast h5
      rw [h6]
      rfl
    · refine ⟨-q i k, Δ.natAbs, Int.natAbs_pos.mpr hΔ, h2, by rwa [abs_neg], ?_⟩
      have h5 : ((Δ.natAbs : ℕ) : ℤ) = -Δ := by omega
      have h6 : ((Δ.natAbs : ℕ) : ℚ) = -(Δ : ℚ) := by exact_mod_cast h5
      rw [h6, Int.cast_neg, neg_div_neg_eq]
      rfl
  · intro V e he hV i
    have hw : ∀ j, |∑ k, (w j k : ℝ) * V k| ≤ (H : ℝ) ^ n * e := by
      intro j
      have h1 : ∀ k, (w j k : ℝ) = (D j : ℝ) * (S (ro j) k : ℝ) := by
        intro k
        have h2 := hDw j k
        rw [← hro j] at h2
        exact_mod_cast h2.symm
      have h3 : ∑ k, (w j k : ℝ) * V k = (D j : ℝ) * ∑ k, (S (ro j) k : ℝ) * V k := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [h1 k, mul_assoc]
      have h4 : (D j : ℝ) ≤ (H : ℝ) ^ n := by exact_mod_cast hDH j
      rw [h3, abs_mul, abs_of_nonneg (Nat.cast_nonneg (D j))]
      exact mul_le_mul h4 (hV (ro j)) (abs_nonneg _) (by positivity)
    have hΔ1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by
      have h1 : 1 ≤ |Δ| := Int.one_le_abs hΔ
      exact_mod_cast h1
    have h1 : ∑ k, (Q i k : ℝ) * V k =
        ∑ j, (x i j : ℝ) / (Δ : ℝ) * ∑ k, (w j k : ℝ) * V k := by
      have h2 : ∀ k, (Q i k : ℝ) = ∑ j, (x i j : ℝ) / (Δ : ℝ) * (w j k : ℝ) := by
        intro k
        have h3 : Q i k = ∑ j, (x i j : ℚ) / (Δ : ℚ) * (w j k : ℚ) := by
          rw [hsym i k]
          exact hQ k i
        rw [h3]
        push_cast
        rfl
      calc ∑ k, (Q i k : ℝ) * V k
          = ∑ k, ∑ j, (x i j : ℝ) / (Δ : ℝ) * ((w j k : ℝ) * V k) := by
            refine sum_congr rfl fun k _ => ?_
            rw [h2 k, sum_mul]
            exact sum_congr rfl fun j _ => mul_assoc _ _ _
        _ = ∑ j, ∑ k, (x i j : ℝ) / (Δ : ℝ) * ((w j k : ℝ) * V k) := sum_comm
        _ = _ := sum_congr rfl fun j _ => (mul_sum _ _ _).symm
    rw [h1]
    calc |∑ j, (x i j : ℝ) / (Δ : ℝ) * ∑ k, (w j k : ℝ) * V k|
        ≤ ∑ j, |(x i j : ℝ) / (Δ : ℝ) * ∑ k, (w j k : ℝ) * V k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin t.card, (Fb : ℝ) * ((H : ℝ) ^ n * e) := sum_le_sum fun j _ => by
          rw [abs_mul, abs_div]
          have h2 : |(x i j : ℝ)| ≤ (Fb : ℝ) := by exact_mod_cast hxb i j
          have h3 : |(x i j : ℝ)| / |(Δ : ℝ)| ≤ (Fb : ℝ) :=
            (div_le_self (abs_nonneg _) hΔ1).trans h2
          exact mul_le_mul h3 (hw j) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = ((t.card : ℝ) * ((Fb : ℝ) * (H : ℝ) ^ n)) * e := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (projK n H : ℝ) * e := by
          refine mul_le_mul_of_nonneg_right ?_ he
          exact_mod_cast hsumK

end

end OpenAI086.Manuscript.Cramer

#print axioms OpenAI086.Manuscript.Cramer.span_projection
