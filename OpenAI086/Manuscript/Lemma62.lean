import OpenAI086.Manuscript.RationalProjection

/-!
# Lemma 6.2 of the manuscript (p. 41): endpoint bounds along a short path

* `Tag`: a normalized curvature tag `(θ, C, λ)` on its own horizontal coordinates.
* `Split`: the assertions (2) for one-variable difference data.  Since `V` is a vector, the
  effective curvature `Λ + ½ VᵀC_sy V + sym(V_fᵀ C_sk V_s)` is a number; with
  `β(x,y) = xᵀCy` one has `VᵀC_sy V = β(V,V)` and
  `V_fᵀC_sk V_s = ½ (β(V_f,V_s) - β(V_s,V_f))`, which is the form used in `eff`.
* `Close r v w H`: the difference data of two tags satisfy (2) at height `H`; an edge of the
  graph of Section 6.1 is `Close` at height `H_ed`.
* `path_endpoints`: tags joined by a path of length `L` are `Close` at height `pathH L N H`.
* `pathH_le`, `log_pathH`: `log pathH` is polynomial in `L`, the dimensions and `log H`.
-/

namespace OpenAI086.Manuscript.TagPath

open Finset Matrix Cramer
open scoped Classical

noncomputable section

/-! ### Bilinear forms -/

section Forms

variable {n : Type*} [Fintype n]

/-- The real matrix of a rational matrix. -/
def rm {a b : Type*} (M : Matrix a b ℚ) : Matrix a b ℝ := M.map (Rat.castHom ℝ)

theorem rm_apply {a b : Type*} (M : Matrix a b ℚ) (i : a) (j : b) :
    rm M i j = ((M i j : ℚ) : ℝ) := rfl

theorem rm_mul {a b : Type*} (M : Matrix a n ℚ) (N : Matrix n b ℚ) :
    rm (M * N) = rm M * rm N := Matrix.map_mul

/-- `β(x,y) = xᵀ C y`. -/
def bf (C : Matrix n n ℚ) (x y : n → ℝ) : ℝ := x ⬝ᵥ (rm C *ᵥ y)

theorem bf_sub_left (C : Matrix n n ℚ) (x y z : n → ℝ) :
    bf C (x - y) z = bf C x z - bf C y z := sub_dotProduct _ _ _

theorem bf_sub_right (C : Matrix n n ℚ) (x y z : n → ℝ) :
    bf C x (y - z) = bf C x y - bf C x z := by
  unfold bf
  rw [Matrix.mulVec_sub, dotProduct_sub]

/-- The skew form of `C - Cᵀ`. -/
def sk (C : Matrix n n ℚ) (x y : n → ℝ) : ℝ := bf C x y - bf C y x

/-- The effective curvature with fast component `f`. -/
def eff (Lam : ℝ) (C : Matrix n n ℚ) (V f : n → ℝ) : ℝ :=
  Lam + 1 / 2 * bf C V V + 1 / 2 * sk C f (V - f)

/-- **Replacing the fast component.**  If `f` and `f'` are orthogonal for the skew form, the
effective curvature changes by a pairing with the slow component only; no unbounded fast
coordinate enters. -/
theorem eff_change (Lam : ℝ) (C : Matrix n n ℚ) (V f f' : n → ℝ) (h : sk C f f' = 0) :
    eff Lam C V f' - eff Lam C V f = 1 / 2 * sk C (f' - f) (V - f) := by
  unfold sk at h
  unfold eff sk
  simp only [bf_sub_left, bf_sub_right]
  linear_combination (-(1 / 2) : ℝ) * h

theorem bf_eq_sum (C : Matrix n n ℚ) (x y : n → ℝ) :
    bf C x y = ∑ a, ∑ b, x a * ((C a b : ℝ) * y b) := by
  show ∑ a, x a * ∑ b, (C a b : ℝ) * y b = _
  exact sum_congr rfl fun a _ => mul_sum _ _ _

theorem bf_bound (C : Matrix n n ℚ) {c X Y : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X)
    (hC : ∀ a b, |(C a b : ℝ)| ≤ c) {x y : n → ℝ} (hx : ∀ a, |x a| ≤ X) (hy : ∀ a, |y a| ≤ Y) :
    |bf C x y| ≤ (Fintype.card n : ℝ) ^ 2 * (X * (c * Y)) := by
  rw [bf_eq_sum]
  calc |∑ a, ∑ b, x a * ((C a b : ℝ) * y b)|
      ≤ ∑ a, |∑ b, x a * ((C a b : ℝ) * y b)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |x a * ((C a b : ℝ) * y b)| :=
        sum_le_sum fun a _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : n, ∑ _b : n, X * (c * Y) := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hx a) (mul_le_mul (hC a b) (hy b) (abs_nonneg _) hc)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hX
    _ = (Fintype.card n : ℝ) ^ 2 * (X * (c * Y)) := by
        rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
        ring

theorem sk_bound (C : Matrix n n ℚ) {c X Y : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hC : ∀ a b, |(C a b : ℝ)| ≤ c) {x y : n → ℝ} (hx : ∀ a, |x a| ≤ X) (hy : ∀ a, |y a| ≤ Y) :
    |sk C x y| ≤ 2 * ((Fintype.card n : ℝ) ^ 2 * (X * (c * Y))) := by
  have h1 := bf_bound C hc hX hC hx hy
  have h2 := bf_bound C hc hY hC hy hx
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  have e : (Fintype.card n : ℝ) ^ 2 * (Y * (c * X)) =
      (Fintype.card n : ℝ) ^ 2 * (X * (c * Y)) := by ring
  rw [e] at h4
  unfold sk
  exact abs_le.mpr ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩

/-- The skew form is the bilinear form of `C - Cᵀ`. -/
theorem sk_eq (C : Matrix n n ℚ) (x y : n → ℝ) : sk C x y = x ⬝ᵥ (rm (C - Cᵀ) *ᵥ y) := by
  have h1 : bf C y x = ∑ a, ∑ b, x a * ((C b a : ℝ) * y b) := by
    rw [bf_eq_sum, sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h2 : x ⬝ᵥ (rm (C - Cᵀ) *ᵥ y) = ∑ a, ∑ b, x a * (((C - Cᵀ) a b : ℝ) * y b) :=
    bf_eq_sum (C - Cᵀ) x y
  unfold sk
  rw [h1, h2, bf_eq_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  have h3 : (C - Cᵀ) a b = C a b - C b a := rfl
  rw [h3, Rat.cast_sub]
  ring

/-- An isotropic rational projection kills the skew form on its real range. -/
theorem sk_isotropic {C P : Matrix n n ℚ} (hs : Pᵀ = P) (h : P * (C - Cᵀ) * P = 0)
    (x y : n → ℝ) : sk C (rm P *ᵥ x) (rm P *ᵥ y) = 0 := by
  have h1 : (rm P)ᵀ = rm P := by
    ext i j
    have h2 : P j i = P i j := congrFun (congrFun hs i) j
    show ((P j i : ℚ) : ℝ) = ((P i j : ℚ) : ℝ)
    rw [h2]
  have h3 : rm P * (rm (C - Cᵀ) * rm P) = 0 := by
    rw [← rm_mul, ← rm_mul, ← Matrix.mul_assoc, h]
    ext i j
    exact Rat.cast_zero
  rw [sk_eq, Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, h1, Matrix.mulVec_mulVec, h3, Matrix.zero_mulVec,
    zero_dotProduct]

/-- Block forms split. -/
theorem bf_blocks {k : Type*} [Fintype k] (C : Matrix n n ℚ) (D : Matrix k k ℚ)
    (x y : n → ℝ) (x' y' : k → ℝ) :
    bf (Matrix.fromBlocks C 0 0 (-D)) (Sum.elim x x') (Sum.elim y y') =
      bf C x y - bf D x' y' := by
  rw [bf_eq_sum, bf_eq_sum, bf_eq_sum, Fintype.sum_sum_type]
  have h1 : ∀ a : n, ∑ b : n ⊕ k, Sum.elim x x' (Sum.inl a) *
      (((Matrix.fromBlocks C 0 0 (-D)) (Sum.inl a) b : ℝ) * Sum.elim y y' b) =
        ∑ b, x a * ((C a b : ℝ) * y b) := by
    intro a
    rw [Fintype.sum_sum_type]
    have h2 : ∑ b : k, Sum.elim x x' (Sum.inl a) *
        (((Matrix.fromBlocks C 0 0 (-D)) (Sum.inl a) (Sum.inr b) : ℝ) *
          Sum.elim y y' (Sum.inr b)) = 0 := by
      refine sum_eq_zero fun b _ => ?_
      show x a * (((0 : ℚ) : ℝ) * y' b) = 0
      rw [Rat.cast_zero, zero_mul, mul_zero]
    rw [h2, add_zero]
    rfl
  have h1' : ∀ a : k, ∑ b : n ⊕ k, Sum.elim x x' (Sum.inr a) *
      (((Matrix.fromBlocks C 0 0 (-D)) (Sum.inr a) b : ℝ) * Sum.elim y y' b) =
        -∑ b, x' a * ((D a b : ℝ) * y' b) := by
    intro a
    rw [Fintype.sum_sum_type]
    have h2 : ∑ b : n, Sum.elim x x' (Sum.inr a) *
        (((Matrix.fromBlocks C 0 0 (-D)) (Sum.inr a) (Sum.inl b) : ℝ) *
          Sum.elim y y' (Sum.inl b)) = 0 := by
      refine sum_eq_zero fun b _ => ?_
      show x' a * (((0 : ℚ) : ℝ) * y b) = 0
      rw [Rat.cast_zero, zero_mul, mul_zero]
    rw [h2, zero_add, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    show x' a * (((-(D a b) : ℚ) : ℝ) * y' b) = -(x' a * ((D a b : ℝ) * y' b))
    rw [Rat.cast_neg]
    ring
  rw [sum_congr rfl fun a _ => h1 a, sum_congr rfl fun a _ => h1' a, sum_neg_distrib]
  ring

theorem mulVec_bound {a : Type*} (P : Matrix a n ℚ) {c X : ℝ} (hc : 0 ≤ c)
    (hP : ∀ i j, |(P i j : ℝ)| ≤ c) {x : n → ℝ} (hx : ∀ j, |x j| ≤ X) (i : a) :
    |(rm P *ᵥ x) i| ≤ (Fintype.card n : ℝ) * (c * X) := by
  show |∑ j, (P i j : ℝ) * x j| ≤ _
  calc |∑ j, (P i j : ℝ) * x j| ≤ ∑ j, |(P i j : ℝ) * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, c * X := sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hP i j) (hx j) (abs_nonneg _) hc
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Forms

/-! ### Heights -/

theorem BH_abs {H : ℕ} {x : ℚ} (h : BH H x) : |(x : ℝ)| ≤ (H : ℝ) := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
  have hp : |(p : ℝ)| ≤ (H : ℝ) := by exact_mod_cast h3
  have e : (x : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [h4]
    push_cast
    rfl
  rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < q)]
  exact (div_le_self (abs_nonneg _) hq).trans hp

theorem BH_zero {H : ℕ} (hH : 1 ≤ H) : BH H 0 :=
  ⟨0, 1, one_pos, hH, by rw [abs_zero]; exact Int.natCast_nonneg _, by simp⟩

/-- Entries of `1 - P`. -/
theorem BH_one_sub {n : Type*} {H : ℕ} {P : Matrix n n ℚ} (h : ∀ i j, BH H (P i j)) (i j : n) :
    BH (2 * H) ((1 - P) i j) := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h i j
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast h1.ne'
  have h2' : (q : ℤ) ≤ (H : ℤ) := by exact_mod_cast h2
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast h1
  have h3' := abs_le.mp h3
  have e : (1 - P) i j = (1 : Matrix n n ℚ) i j - P i j := rfl
  by_cases hij : i = j
  · refine ⟨(q : ℤ) - p, q, h1, by omega, ?_, ?_⟩
    · push_cast
      exact abs_le.mpr ⟨by linarith [h3'.1, h3'.2], by linarith [h3'.1, h3'.2]⟩
    · rw [e, hij, Matrix.one_apply_eq, ← hij, h4]
      push_cast
      field_simp
  · refine ⟨-p, q, h1, by omega, ?_, ?_⟩
    · rw [abs_neg]
      push_cast
      linarith
    · rw [e, Matrix.one_apply_ne hij, h4]
      push_cast
      ring

/-! ### Tags and the splitting (2) -/

/-- A normalized curvature tag. -/
structure Tag (k : Type*) where
  θ : k → ℝ
  C : Matrix k k ℚ
  lam : ℝ

/-- The assertions (2) for one-variable data `(V, C, Λ)`: a rational projection onto an
isotropic subspace, of height at most `H` together with its complement, with slow component
and effective curvature at most `H`. -/
def Split {n : Type*} [Fintype n] (C : Matrix n n ℚ) (V : n → ℝ) (Lam : ℝ) (H : ℕ) : Prop :=
  ∃ P : Matrix n n ℚ, Pᵀ = P ∧ P * P = P ∧ P * (C - Cᵀ) * P = 0 ∧
    (∀ i j, BH H (P i j)) ∧ (∀ i j, BH H ((1 - P) i j)) ∧
    (∀ i, |(V - rm P *ᵥ V) i| ≤ (H : ℝ)) ∧ |eff Lam C V (rm P *ᵥ V)| ≤ (H : ℝ)

/-- The difference data of two tags at interval length `r` satisfy (2) at height `H`. -/
def Close {k k' : Type*} [Fintype k] [Fintype k'] (r : ℝ) (v : Tag k) (w : Tag k') (H : ℕ) :
    Prop :=
  Split (Matrix.fromBlocks v.C 0 0 (-w.C)) (Sum.elim (r • v.θ) (r • w.θ))
    (r ^ 2 * (v.lam - w.lam)) H

/-! ### The joint coordinate space -/

section Joint

variable {κ : ℕ → Type*} [∀ i, Fintype (κ i)] {L : ℕ}

/-- All horizontal coordinates on the path. -/
abbrev J (κ : ℕ → Type*) (L : ℕ) := Σ i : Fin (L + 1), κ i

/-- The coordinates of the pair `(i,j)` inside the joint space. -/
def em {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) : κ i ⊕ κ j → J κ L :=
  Sum.elim (fun a => ⟨⟨i, hi⟩, a⟩) fun a => ⟨⟨j, hj⟩, a⟩

theorem em_injective {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) (hij : i ≠ j) :
    Function.Injective (em (κ := κ) hi hj) := by
  rintro (a | a) (b | b) h
  · have h1 : (⟨⟨i, hi⟩, a⟩ : J κ L) = ⟨⟨i, hi⟩, b⟩ := h
    rw [eq_of_heq (Sigma.mk.inj h1).2]
  · have h1 : (⟨⟨i, hi⟩, a⟩ : J κ L) = ⟨⟨j, hj⟩, b⟩ := h
    exact absurd (congrArg (fun z : J κ L => (z.1 : ℕ)) h1) hij
  · have h1 : (⟨⟨j, hj⟩, a⟩ : J κ L) = ⟨⟨i, hi⟩, b⟩ := h
    exact absurd (congrArg (fun z : J κ L => (z.1 : ℕ)) h1) (Ne.symm hij)
  · have h1 : (⟨⟨j, hj⟩, a⟩ : J κ L) = ⟨⟨j, hj⟩, b⟩ := h
    rw [eq_of_heq (Sigma.mk.inj h1).2]

/-- The coordinates of one tag. -/
def sl (x : J κ L → ℝ) (i : ℕ) (a : κ i) : ℝ :=
  if h : i < L + 1 then x ⟨⟨i, h⟩, a⟩ else 0

/-- The coordinates of a pair of tags. -/
def pv (x : J κ L → ℝ) (i j : ℕ) : κ i ⊕ κ j → ℝ := Sum.elim (sl x i) (sl x j)

theorem pv_eq (x : J κ L → ℝ) {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) (b : κ i ⊕ κ j) :
    pv x i j b = x (em hi hj b) := by
  rcases b with a | a
  · exact dif_pos hi
  · exact dif_pos hj

theorem pv_sub (x y : J κ L → ℝ) {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) :
    pv (x - y) i j = pv x i j - pv y i j := by
  funext b
  show _ = pv x i j b - pv y i j b
  rw [pv_eq _ hi hj, pv_eq _ hi hj, pv_eq _ hi hj]
  rfl

variable (T : ∀ i, Tag (κ i)) (r : ℝ)

/-- The concatenation of the normalized horizontal vectors. -/
def joint (L : ℕ) : J κ L → ℝ := fun z => r * (T z.1).θ z.2

/-- The curvature matrix of the difference data. -/
def CD (i j : ℕ) : Matrix (κ i ⊕ κ j) (κ i ⊕ κ j) ℚ := Matrix.fromBlocks (T i).C 0 0 (-(T j).C)

theorem pv_joint {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) :
    pv (joint T r L) i j = Sum.elim (r • (T i).θ) (r • (T j).θ) := by
  funext b
  rw [pv_eq _ hi hj]
  rcases b with a | a <;> rfl

theorem bf_pair (x y : J κ L → ℝ) (i j : ℕ) :
    bf (CD T i j) (pv x i j) (pv y i j) =
      bf (T i).C (sl x i) (sl y i) - bf (T j).C (sl x j) (sl y j) := bf_blocks _ _ _ _ _ _

theorem bf_telescope (x y : J κ L → ℝ) :
    ∑ e ∈ range L, bf (CD T e (e + 1)) (pv x e (e + 1)) (pv y e (e + 1)) =
      bf (CD T 0 L) (pv x 0 L) (pv y 0 L) := by
  rw [bf_pair, sum_congr rfl fun e _ => bf_pair T x y e (e + 1)]
  exact sum_range_sub' (fun i => bf (T i).C (sl x i) (sl y i)) L

theorem sk_telescope (x y : J κ L → ℝ) :
    ∑ e ∈ range L, sk (CD T e (e + 1)) (pv x e (e + 1)) (pv y e (e + 1)) =
      sk (CD T 0 L) (pv x 0 L) (pv y 0 L) := by
  unfold sk
  rw [sum_sub_distrib, bf_telescope, bf_telescope]

/-- The difference of quadratic coefficients. -/
def LD (i j : ℕ) : ℝ := r ^ 2 * ((T i).lam - (T j).lam)

/-- **Telescoping of the effective curvatures** for joint fast and slow components. -/
theorem eff_telescope (x f : J κ L → ℝ) :
    ∑ e ∈ range L, eff (LD T r e (e + 1)) (CD T e (e + 1)) (pv x e (e + 1)) (pv f e (e + 1)) =
      eff (LD T r 0 L) (CD T 0 L) (pv x 0 L) (pv f 0 L) := by
  -- the skew pairing of the fast component with itself vanishes
  have hself : ∀ i j : ℕ, eff (LD T r i j) (CD T i j) (pv x i j) (pv f i j) =
      LD T r i j + 1 / 2 * bf (CD T i j) (pv x i j) (pv x i j) +
        1 / 2 * sk (CD T i j) (pv f i j) (pv x i j) := by
    intro i j
    unfold eff sk
    rw [bf_sub_left, bf_sub_right]
    ring
  have hLD : ∑ e ∈ range L, LD T r e (e + 1) = LD T r 0 L := by
    have h := sum_range_sub' (fun i => r ^ 2 * (T i).lam) L
    unfold LD
    rw [mul_sub, ← h]
    exact sum_congr rfl fun e _ => mul_sub _ _ _
  rw [hself 0 L, sum_congr rfl fun e _ => hself e (e + 1), sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, bf_telescope, sk_telescope, hLD]

/-- Entries of the difference curvature. -/
theorem CD_bound {H : ℕ} {i j : ℕ} (hi : ∀ a b, |((T i).C a b : ℝ)| ≤ (H : ℝ))
    (hj : ∀ a b, |((T j).C a b : ℝ)| ≤ (H : ℝ)) (a b : κ i ⊕ κ j) :
    |((CD T i j) a b : ℝ)| ≤ (H : ℝ) := by
  have h0 : |(((0 : ℚ) : ℚ) : ℝ)| ≤ (H : ℝ) := by
    rw [Rat.cast_zero, abs_zero]
    exact Nat.cast_nonneg _
  rcases a with a | a <;> rcases b with b | b
  · exact hi a b
  · exact h0
  · exact h0
  · show |((-((T j).C a b) : ℚ) : ℝ)| ≤ (H : ℝ)
    rw [Rat.cast_neg, abs_neg]
    exact hj a b

end Joint

/-! ### The final height -/

/-- The endpoint height; `N` bounds all dimensions, `L` is the length of the path. -/
def pathH (L N H : ℕ) : ℕ :=
  let K1 := projK N H
  let K2 := projK N (2 * K1)
  L * (H + N ^ 2 * (H * ((1 + K1) * (H * H)))) +
    N ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) + (1 + N * K2) * (K1 * H) + 2 * K2

/-- **Quasipolynomial size of the endpoint height.** -/
theorem pathH_le {L N H Z : ℕ} (hH : 1 ≤ H) (hZ : (L + 2) * (N + 2) * (H + 2) ≤ Z) :
    pathH L N H ≤ Z ^ (60 * (N + 1) ^ 4) := by
  have hHZ : H + 2 ≤ Z := by
    refine le_trans ?_ hZ
    calc H + 2 = 1 * (H + 2) := (one_mul _).symm
      _ ≤ (L + 2) * (N + 2) * (H + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (by omega))
  have hNZ : N + 2 ≤ Z := by
    refine le_trans ?_ hZ
    calc N + 2 = 1 * (N + 2) * 1 := by ring
      _ ≤ (L + 2) * (N + 2) * (H + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have hLZ : L + 2 ≤ Z := by
    refine le_trans ?_ hZ
    calc L + 2 = (L + 2) * 1 * 1 := by ring
      _ ≤ (L + 2) * (N + 2) * (H + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have hZ2 : 2 ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  obtain ⟨M, hM⟩ : ∃ M, M = N + 1 := ⟨N + 1, rfl⟩
  have hM1 : 1 ≤ M := by omega
  have hN : N = M - 1 := by omega
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM1
  have hNM : N ≤ M := by omega
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hM4 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by norm_num)
  have hM41 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM1
  have hN2 : N * N ≤ M ^ 2 := by nlinarith
  set K1 := projK N H with hK1
  set K2 := projK N (2 * K1) with hK2
  -- first projection
  have e1 : K1 ≤ Z ^ (6 * M ^ 2) := by
    refine (projK_le (k := 1) hZ1 (by omega) (by rw [pow_one]; omega)).trans
      (Nat.pow_le_pow_right hZ1 ?_)
    calc 1 + N + (1 + 2 * 1 * N) * N + 1 * N = 1 + 3 * N + 2 * (N * N) := by ring
      _ ≤ 6 * M ^ 2 := by linarith
  have e1' : 2 * K1 ≤ Z ^ (7 * M ^ 2) := by
    calc 2 * K1 ≤ Z * Z ^ (6 * M ^ 2) := Nat.mul_le_mul hZ2 e1
      _ = Z ^ (6 * M ^ 2 + 1) := by ring
      _ ≤ Z ^ (7 * M ^ 2) := Nat.pow_le_pow_right hZ1 (by omega)
  -- second projection
  have e2 : K2 ≤ Z ^ (24 * M ^ 4) := by
    refine (projK_le (k := 7 * M ^ 2) hZ1 (by omega) e1').trans (Nat.pow_le_pow_right hZ1 ?_)
    have a1 : M ^ 2 * (N * N) ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_left _ hN2
    have a2 : M ^ 2 * N ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_left _ (hNM.trans hMM)
    have a3 : M ^ 2 * M ^ 2 = M ^ 4 := by ring
    rw [a3] at a1 a2
    calc 1 + N + (1 + 2 * (7 * M ^ 2) * N) * N + 7 * M ^ 2 * N
        = 1 + 2 * N + 14 * (M ^ 2 * (N * N)) + 7 * (M ^ 2 * N) := by ring
      _ ≤ 24 * M ^ 4 := by linarith
  have hH' : H ≤ Z := by omega
  have hN' : N ≤ Z := by omega
  have hL' : L ≤ Z := by omega
  have pw : ∀ {a : ℕ}, a ≤ 59 * M ^ 4 → Z ^ a ≤ Z ^ (59 * M ^ 4) :=
    fun h => Nat.pow_le_pow_right hZ1 h
  -- the pieces
  have p1 : L * H ≤ Z ^ (59 * M ^ 4) := by
    calc L * H ≤ Z * Z := Nat.mul_le_mul hL' hH'
      _ = Z ^ 2 := by ring
      _ ≤ _ := pw (by omega)
  have p2 : L * (N ^ 2 * (H * ((1 + K1) * (H * H)))) ≤ Z ^ (59 * M ^ 4) := by
    have h1 : 1 + K1 ≤ Z * Z ^ (6 * M ^ 2) := by
      have h2 : 1 ≤ Z ^ (6 * M ^ 2) := Nat.one_le_pow _ _ hZ1
      nlinarith
    calc L * (N ^ 2 * (H * ((1 + K1) * (H * H))))
        ≤ Z * (Z ^ 2 * (Z * ((Z * Z ^ (6 * M ^ 2)) * (Z * Z)))) :=
          Nat.mul_le_mul hL' (Nat.mul_le_mul (Nat.pow_le_pow_left hN' 2)
            (Nat.mul_le_mul hH' (Nat.mul_le_mul h1 (Nat.mul_le_mul hH' hH'))))
      _ = Z ^ (6 * M ^ 2 + 7) := by ring
      _ ≤ _ := pw (by omega)
  have p3 : N ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) ≤ Z ^ (59 * M ^ 4) := by
    calc N ^ 3 * (H * (H * (H * (K1 * (K1 * K2)))))
        ≤ Z ^ 3 * (Z * (Z * (Z * (Z ^ (6 * M ^ 2) * (Z ^ (6 * M ^ 2) * Z ^ (24 * M ^ 4)))))) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hN' 3) (Nat.mul_le_mul hH' (Nat.mul_le_mul hH'
            (Nat.mul_le_mul hH' (Nat.mul_le_mul e1 (Nat.mul_le_mul e1 e2)))))
      _ = Z ^ (6 * M ^ 2 + 6 * M ^ 2 + 24 * M ^ 4 + 6) := by ring
      _ ≤ _ := pw (by omega)
  have p4 : (1 + N * K2) * (K1 * H) ≤ Z ^ (59 * M ^ 4) := by
    have h1 : 1 + N * K2 ≤ Z * Z ^ (24 * M ^ 4) := by
      have h2 : 1 ≤ Z ^ (24 * M ^ 4) := Nat.one_le_pow _ _ hZ1
      have h3 : N * K2 ≤ N * Z ^ (24 * M ^ 4) := Nat.mul_le_mul_left _ e2
      have h4 : (N + 1) * Z ^ (24 * M ^ 4) ≤ Z * Z ^ (24 * M ^ 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have h5 : (N + 1) * Z ^ (24 * M ^ 4) = N * Z ^ (24 * M ^ 4) + Z ^ (24 * M ^ 4) := by ring
      omega
    calc (1 + N * K2) * (K1 * H) ≤ (Z * Z ^ (24 * M ^ 4)) * (Z ^ (6 * M ^ 2) * Z) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul e1 hH')
      _ = Z ^ (24 * M ^ 4 + 6 * M ^ 2 + 2) := by ring
      _ ≤ _ := pw (by omega)
  have p5 : 2 * K2 ≤ Z ^ (59 * M ^ 4) := by
    calc 2 * K2 ≤ Z * Z ^ (24 * M ^ 4) := Nat.mul_le_mul hZ2 e2
      _ = Z ^ (24 * M ^ 4 + 1) := by ring
      _ ≤ _ := pw (by omega)
  -- five pieces, and `5 ≤ Z`
  have hZ5 : 5 ≤ Z := by
    refine le_trans ?_ hZ
    calc 5 ≤ 2 * 2 * 3 := by norm_num
      _ ≤ (L + 2) * (N + 2) * (H + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hsum : pathH L N H ≤ 5 * Z ^ (59 * M ^ 4) := by
    have e : pathH L N H = L * H + L * (N ^ 2 * (H * ((1 + K1) * (H * H)))) +
        N ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) + (1 + N * K2) * (K1 * H) + 2 * K2 := by
      show L * (H + N ^ 2 * (H * ((1 + K1) * (H * H)))) + _ + _ + _ = _
      rw [mul_add]
    rw [e]
    omega
  rw [← hM]
  calc pathH L N H ≤ 5 * Z ^ (59 * M ^ 4) := hsum
    _ ≤ Z * Z ^ (59 * M ^ 4) := Nat.mul_le_mul_right _ hZ5
    _ = Z ^ (59 * M ^ 4 + 1) := by ring
    _ ≤ Z ^ (60 * M ^ 4) := Nat.pow_le_pow_right hZ1 (by omega)

/-- `log H'` is polynomial in the length, the dimensions and `log H`. -/
theorem log_pathH {L N H : ℕ} (hH : 1 ≤ H) : Real.log (pathH L N H) ≤
    60 * ((N : ℝ) + 1) ^ 4 * Real.log (((L : ℝ) + 2) * ((N : ℝ) + 2) * ((H : ℝ) + 2)) := by
  have h1 := pathH_le (L := L) (N := N) hH le_rfl
  rcases Nat.eq_zero_or_pos (pathH L N H) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    have h2 : (1 : ℝ) ≤ ((L : ℝ) + 2) * ((N : ℝ) + 2) * ((H : ℝ) + 2) := by
      have a1 : (1 : ℝ) ≤ ((L : ℝ) + 2) * ((N : ℝ) + 2) := by nlinarith
      nlinarith
    exact mul_nonneg (by positivity) (Real.log_nonneg h2)
  · have h2 : (pathH L N H : ℝ) ≤
        (((L : ℝ) + 2) * ((N : ℝ) + 2) * ((H : ℝ) + 2)) ^ (60 * (N + 1) ^ 4) := by
      exact_mod_cast h1
    have h3 : (0 : ℝ) < pathH L N H := by exact_mod_cast h0
    have h4 := Real.log_le_log h3 h2
    rw [Real.log_pow] at h4
    push_cast at h4
    exact h4

/-! ### Lemma 6.2 -/

section Main

variable {κ : ℕ → Type*} [∀ i, Fintype (κ i)]

/-- **Lemma 6.2.**  If consecutive tags on a path of length `L` are `Close` at height `H`
(that is, joined by edges), the two endpoints are `Close` at height `pathH L N H`, where `N`
bounds the number of joint and of endpoint coordinates.  By `log_pathH` the logarithm of the
new height is polynomial in `L`, `N` and `log H`. -/
theorem path_endpoints (T : ∀ i, Tag (κ i)) (r : ℝ) (L N H : ℕ) (hH : 1 ≤ H)
    (hN : Fintype.card (J κ L) ≤ N) (hN' : Fintype.card (κ 0 ⊕ κ L) ≤ N)
    (hC : ∀ i ≤ L, ∀ a b, |((T i).C a b : ℝ)| ≤ (H : ℝ))
    (hedge : ∀ e < L, Close r (T e) (T (e + 1)) H) :
    Close r (T 0) (T L) (pathH L N H) := by
  set V : J κ L → ℝ := joint T r L with hVdef
  set K1 := projK N H with hK1
  set K2 := projK N (2 * K1) with hK2
  have hK11 : 1 ≤ K1 := one_le_projK N hH
  have hHR : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hK1R : (1 : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast hK11
  have hK2R : (0 : ℝ) ≤ (K2 : ℝ) := Nat.cast_nonneg _
  have hNR : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hedge' : ∀ e : Fin L, ∃ P : Matrix (κ e ⊕ κ (e + 1)) (κ e ⊕ κ (e + 1)) ℚ,
      Pᵀ = P ∧ P * P = P ∧ P * (CD T e (e + 1) - (CD T e (e + 1))ᵀ) * P = 0 ∧
      (∀ i j, BH H (P i j)) ∧ (∀ i j, BH H ((1 - P) i j)) ∧
      (∀ i, |(pv V e (e + 1) - rm P *ᵥ pv V e (e + 1)) i| ≤ (H : ℝ)) ∧
      |eff (LD T r e (e + 1)) (CD T e (e + 1)) (pv V e (e + 1)) (rm P *ᵥ pv V e (e + 1))| ≤
        (H : ℝ) := by
    intro e
    have h := hedge e e.isLt
    rw [hVdef, pv_joint T r (Nat.lt_succ_of_lt e.isLt) (Nat.succ_lt_succ e.isLt)]
    exact h
  choose P hPs hPi hPiso hPh hPh' hPV hPeff using hedge'
  have hlt : ∀ e : Fin L, (e : ℕ) < L + 1 := fun e => Nat.lt_succ_of_lt e.isLt
  have hlt' : ∀ e : Fin L, (e : ℕ) + 1 < L + 1 := fun e => Nat.succ_lt_succ e.isLt
  /- The joint linear system: on every edge the slow part of the restriction vanishes. -/
  let S : Matrix (Σ e : Fin L, κ e ⊕ κ (e + 1)) (J κ L) ℚ := Matrix.of fun z i =>
    ∑ b, if em (hlt z.1) (hlt' z.1) b = i then (1 - P z.1) z.2 b else 0
  have hSx : ∀ (x : J κ L → ℝ) (e : Fin L) (a : κ e ⊕ κ (e + 1)),
      (rm S *ᵥ x) ⟨e, a⟩ = (pv x e (e + 1) - rm (P e) *ᵥ pv x e (e + 1)) a := by
    intro x e a
    have h1 : (rm S *ᵥ x) ⟨e, a⟩ =
        ∑ i, ((∑ b, if em (hlt e) (hlt' e) b = i then (1 - P e) a b else 0 : ℚ) : ℝ) * x i := rfl
    have h2 : ∀ i, ((∑ b, if em (hlt e) (hlt' e) b = i then (1 - P e) a b else 0 : ℚ) : ℝ) *
        x i = ∑ b, if em (hlt e) (hlt' e) b = i then (((1 - P e) a b : ℚ) : ℝ) * x i else 0 := by
      intro i
      rw [Rat.cast_sum, sum_mul]
      refine sum_congr rfl fun b _ => ?_
      split_ifs
      · rfl
      · rw [Rat.cast_zero, zero_mul]
    rw [h1, sum_congr rfl fun i _ => h2 i, sum_comm]
    have h3 : ∀ b, (∑ i, if em (hlt e) (hlt' e) b = i then (((1 - P e) a b : ℚ) : ℝ) * x i
        else 0) = (((1 - P e) a b : ℚ) : ℝ) * pv x e (e + 1) b := by
      intro b
      rw [Finset.sum_ite_eq, if_pos (mem_univ _), pv_eq x (hlt e) (hlt' e) b]
    rw [sum_congr rfl fun b _ => h3 b]
    have h4 : ∀ b, (((1 - P e) a b : ℚ) : ℝ) =
        (((1 : Matrix (κ e ⊕ κ (e + 1)) (κ e ⊕ κ (e + 1)) ℚ) a b : ℚ) : ℝ) -
          ((P e a b : ℚ) : ℝ) := fun b => Rat.cast_sub _ _
    have h6 : ∀ b, (((1 - P e) a b : ℚ) : ℝ) * pv x e (e + 1) b =
        (((1 : Matrix (κ e ⊕ κ (e + 1)) (κ e ⊕ κ (e + 1)) ℚ) a b : ℚ) : ℝ) * pv x e (e + 1) b -
          ((P e a b : ℚ) : ℝ) * pv x e (e + 1) b := by
      intro b
      rw [h4 b, sub_mul]
    rw [sum_congr rfl fun b _ => h6 b, sum_sub_distrib]
    have h5 : ∑ b, (((1 : Matrix (κ e ⊕ κ (e + 1)) (κ e ⊕ κ (e + 1)) ℚ) a b : ℚ) : ℝ) *
        pv x e (e + 1) b = pv x e (e + 1) a := by
      rw [sum_eq_single a]
      · rw [Matrix.one_apply_eq, Rat.cast_one, one_mul]
      · intro b _ hb
        rw [Matrix.one_apply_ne (Ne.symm hb), Rat.cast_zero, zero_mul]
      · intro ha
        exact absurd (mem_univ a) ha
    rw [h5]
    rfl
  have hSh : ∀ z i, BH H (S z i) := by
    rintro ⟨e, a⟩ i
    show BH H (∑ b, if em (hlt e) (hlt' e) b = i then (1 - P e) a b else 0)
    by_cases hex : ∃ b, em (hlt e) (hlt' e) b = i
    · obtain ⟨b, hb⟩ := hex
      have h1 : (∑ b', if em (hlt e) (hlt' e) b' = i then (1 - P e) a b' else 0) =
          (1 - P e) a b := by
        rw [sum_eq_single b]
        · exact if_pos hb
        · intro b' _ hne
          refine if_neg fun h => hne ?_
          exact em_injective (hlt e) (hlt' e) (by omega) (h.trans hb.symm)
        · intro h
          exact absurd (mem_univ b) h
      rw [h1]
      exact hPh' e a b
    · have h1 : (∑ b', if em (hlt e) (hlt' e) b' = i then (1 - P e) a b' else 0) = 0 :=
        sum_eq_zero fun b' _ => if_neg fun h => hex ⟨b', h⟩
      rw [h1]
      exact BH_zero hH
  obtain ⟨Q, _, _, _, hSQ, _, hQh, hQV⟩ := span_projection S hH hSh
  have hKJ : projK (Fintype.card (J κ L)) H ≤ K1 := projK_mono hN hH le_rfl
  have hQh1 : ∀ i j, BH K1 (Q i j) := fun i j => (hQh i j).mono hKJ
  /- The joint fast component of `x` is `x - Q x`; it solves the system. -/
  let F : (J κ L → ℝ) → J κ L → ℝ := fun x => x - rm Q *ᵥ x
  have hFU : ∀ x, rm S *ᵥ F x = 0 := by
    intro x
    show rm S *ᵥ (x - rm Q *ᵥ x) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← rm_mul, hSQ, sub_self]
  have hFe : ∀ x (e : Fin L), pv (F x) e (e + 1) = rm (P e) *ᵥ pv (F x) e (e + 1) := by
    intro x e
    funext a
    have h1 := hSx (F x) e a
    rw [hFU x] at h1
    exact (sub_eq_zero.mp h1.symm)
  /- Bounded slow part of the concatenated vector. -/
  have hslow : ∀ i, |(V - F V) i| ≤ (K1 : ℝ) * H := by
    intro i
    have h1 := hQV V (H : ℝ) (by linarith) (fun z => by
      obtain ⟨e, a⟩ := z
      have h2 := hSx V e a
      have h3 : ∑ i, (S ⟨e, a⟩ i : ℝ) * V i = (rm S *ᵥ V) ⟨e, a⟩ := rfl
      rw [h3, h2]
      exact hPV e a) i
    have h4 : (V - F V) i = ∑ k, (Q i k : ℝ) * V k := by
      show V i - (V i - (rm Q *ᵥ V) i) = _
      rw [sub_sub_cancel]
      rfl
    rw [h4]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact_mod_cast hKJ
  have hslowp : ∀ {i j : ℕ} (hi : i < L + 1) (hj : j < L + 1) (b : κ i ⊕ κ j),
      |(pv V i j - pv (F V) i j) b| ≤ (K1 : ℝ) * H := by
    intro i j hi hj b
    rw [← pv_sub V (F V) hi hj, pv_eq _ hi hj]
    exact hslow _
  /- Each edge: replace its fast component by the restriction of the joint one. -/
  have hedgeeff : ∀ e ∈ range L,
      |eff (LD T r e (e + 1)) (CD T e (e + 1)) (pv V e (e + 1)) (pv (F V) e (e + 1))| ≤
        (H : ℝ) + (N : ℝ) ^ 2 * (H * ((1 + K1) * (H * H))) := by
    intro e' he'
    obtain ⟨e, rfl⟩ : ∃ e : Fin L, (e : ℕ) = e' := ⟨⟨e', mem_range.mp he'⟩, rfl⟩
    set W := pv V e (e + 1)
    set f := rm (P e) *ᵥ W
    set f' := pv (F V) e (e + 1)
    have hiso : sk (CD T e (e + 1)) f f' = 0 := by
      have h1 : f' = rm (P e) *ᵥ f' := hFe V e
      rw [h1]
      exact sk_isotropic (hPs e) (hPiso e) W f'
    have h2 := eff_change (LD T r e (e + 1)) (CD T e (e + 1)) W f f' hiso
    have hd : ∀ b, |(f' - f) b| ≤ (1 + (K1 : ℝ)) * H := by
      intro b
      have k1 := abs_le.mp (hPV e b)
      have k2 := abs_le.mp (hslowp (hlt e) (hlt' e) b)
      have k3 : (f' - f) b = (W - f) b - (W - f') b := by
        show f' b - f b = (W b - f b) - (W b - f' b)
        ring
      have k1' : -(H : ℝ) ≤ (W - f) b ∧ (W - f) b ≤ (H : ℝ) := k1
      have k2' : -((K1 : ℝ) * H) ≤ (W - f') b ∧ (W - f') b ≤ (K1 : ℝ) * H := k2
      rw [k3]
      exact abs_le.mpr ⟨by linarith [k1'.1, k2'.2], by linarith [k1'.2, k2'.1]⟩
    have h3 := sk_bound (CD T e (e + 1)) (c := (H : ℝ)) (by linarith) (by positivity)
      (by linarith) (CD_bound T (hC e e.isLt.le) (hC (e + 1) e.isLt)) hd (hPV e)
    have hcard : (Fintype.card (κ e ⊕ κ (e + 1)) : ℝ) ≤ (N : ℝ) := by
      have k1 := Fintype.card_le_of_injective _
        (em_injective (κ := κ) (hlt e) (hlt' e) (by omega))
      exact_mod_cast k1.trans hN
    have h4 : (Fintype.card (κ e ⊕ κ (e + 1)) : ℝ) ^ 2 * ((1 + (K1 : ℝ)) * H * (H * H)) ≤
        (N : ℝ) ^ 2 * ((1 + (K1 : ℝ)) * H * (H * H)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)
    have h5 : (N : ℝ) ^ 2 * ((1 + (K1 : ℝ)) * H * (H * H)) =
        (N : ℝ) ^ 2 * (H * ((1 + K1) * (H * H))) := by ring
    have h6 := abs_le.mp h3
    have h7 : -(H : ℝ) ≤ eff (LD T r e (e + 1)) (CD T e (e + 1)) W f ∧
        eff (LD T r e (e + 1)) (CD T e (e + 1)) W f ≤ (H : ℝ) := abs_le.mp (hPeff e)
    have h6' : -(2 * ((Fintype.card (κ e ⊕ κ (e + 1)) : ℝ) ^ 2 *
        ((1 + (K1 : ℝ)) * H * (H * H)))) ≤ sk (CD T e (e + 1)) (f' - f) (W - f) ∧
        sk (CD T e (e + 1)) (f' - f) (W - f) ≤ 2 * ((Fintype.card (κ e ⊕ κ (e + 1)) : ℝ) ^ 2 *
        ((1 + (K1 : ℝ)) * H * (H * H))) := h6
    exact abs_le.mpr ⟨by linarith [h6'.1, h7.1], by linarith [h6'.2, h7.2]⟩
  /- Sum over the edges. -/
  have hsum : |eff (LD T r 0 L) (CD T 0 L) (pv V 0 L) (pv (F V) 0 L)| ≤
      (L : ℝ) * ((H : ℝ) + (N : ℝ) ^ 2 * (H * ((1 + K1) * (H * H)))) := by
    rw [← eff_telescope]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hedgeeff).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]
  /- The endpoint image of the joint fast space is isotropic. -/
  have hisoU : ∀ x y, sk (CD T 0 L) (pv (F x) 0 L) (pv (F y) 0 L) = 0 := by
    intro x y
    rw [← sk_telescope]
    refine sum_eq_zero fun e' he' => ?_
    obtain ⟨e, rfl⟩ : ∃ e : Fin L, (e : ℕ) = e' := ⟨⟨e', mem_range.mp he'⟩, rfl⟩
    rw [hFe x e, hFe y e]
    exact sk_isotropic (hPs e) (hPiso e) _ _
  have h0L : 0 < L + 1 := Nat.succ_pos L
  have hLL : L < L + 1 := Nat.lt_succ_self L
  let S2 : Matrix (J κ L) (κ 0 ⊕ κ L) ℚ := Matrix.of fun k a => (1 - Q) (em h0L hLL a) k
  have hS2h : ∀ k a, BH (2 * K1) (S2 k a) := fun k a => BH_one_sub hQh1 _ _
  have hS2row : ∀ k, (fun a => ((S2 k a : ℚ) : ℝ)) = pv (F (Pi.single k 1)) 0 L := by
    intro k
    funext a
    rw [pv_eq _ h0L hLL]
    show (((1 : Matrix (J κ L) (J κ L) ℚ) (em h0L hLL a) k - Q (em h0L hLL a) k : ℚ) : ℝ) =
      (Pi.single k 1 : J κ L → ℝ) (em h0L hLL a) -
        ∑ i, (Q (em h0L hLL a) i : ℝ) * (Pi.single k 1 : J κ L → ℝ) i
    have h1 : ∑ i, (Q (em h0L hLL a) i : ℝ) * (Pi.single k 1 : J κ L → ℝ) i =
        (Q (em h0L hLL a) k : ℝ) := by
      rw [sum_eq_single k]
      · rw [Pi.single_eq_same, mul_one]
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi, mul_zero]
      · intro h
        exact absurd (mem_univ k) h
    rw [h1, Rat.cast_sub]
    congr 1
    by_cases h : em h0L hLL a = k
    · rw [h, Matrix.one_apply_eq, Pi.single_eq_same, Rat.cast_one]
    · rw [Matrix.one_apply_ne h, Pi.single_eq_of_ne h, Rat.cast_zero]
  have h2K1 : 1 ≤ 2 * K1 := by omega
  obtain ⟨P', M, hP's, hP'i, hP'S, hP'M, hP'h, _⟩ := span_projection S2 h2K1 hS2h
  have hP'h2 : ∀ i j, BH K2 (P' i j) := fun i j => (hP'h i j).mono (projK_mono hN' h2K1 le_rfl)
  have hP'iso : P' * (CD T 0 L - (CD T 0 L)ᵀ) * P' = 0 := by
    have h1 : S2 * (CD T 0 L - (CD T 0 L)ᵀ) * S2ᵀ = 0 := by
      ext k l
      have h2 := hisoU (Pi.single k 1) (Pi.single l 1)
      rw [← hS2row k, ← hS2row l, sk_eq] at h2
      have h3 : (S2 * (CD T 0 L - (CD T 0 L)ᵀ) * S2ᵀ) k l =
          ∑ a, S2 k a * ∑ b, (CD T 0 L - (CD T 0 L)ᵀ) a b * S2 l b := by
        rw [Matrix.mul_assoc]
        rfl
      have h4 : (((S2 * (CD T 0 L - (CD T 0 L)ᵀ) * S2ᵀ) k l : ℚ) : ℝ) = 0 := by
        rw [h3, ← h2, Rat.cast_sum]
        show _ = ∑ a, (S2 k a : ℝ) * ∑ b, ((CD T 0 L - (CD T 0 L)ᵀ) a b : ℝ) * (S2 l b : ℝ)
        refine sum_congr rfl fun a _ => ?_
        rw [Rat.cast_mul, Rat.cast_sum]
        congr 1
        exact sum_congr rfl fun b _ => Rat.cast_mul _ _
      show (S2 * (CD T 0 L - (CD T 0 L)ᵀ) * S2ᵀ) k l = 0
      exact_mod_cast h4
    have h5 : P' = Mᵀ * S2 := by
      rw [← hP's, hP'M, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc P' * (CD T 0 L - (CD T 0 L)ᵀ) * P'
        = (Mᵀ * S2) * (CD T 0 L - (CD T 0 L)ᵀ) * (S2ᵀ * M) := by
          rw [← h5, ← hP'M]
      _ = Mᵀ * (S2 * (CD T 0 L - (CD T 0 L)ᵀ) * S2ᵀ) * M := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
  /- The restricted joint fast vector lies in the endpoint fast space. -/
  have hfix : rm P' *ᵥ pv (F V) 0 L = pv (F V) 0 L := by
    have h1 : pv (F V) 0 L = (rm S2)ᵀ *ᵥ V := by
      funext a
      rw [pv_eq _ h0L hLL]
      show V (em h0L hLL a) - ∑ i, (Q (em h0L hLL a) i : ℝ) * V i =
        ∑ k, (((1 : Matrix (J κ L) (J κ L) ℚ) (em h0L hLL a) k -
          Q (em h0L hLL a) k : ℚ) : ℝ) * V k
      have h2 : ∀ k, (((1 : Matrix (J κ L) (J κ L) ℚ) (em h0L hLL a) k -
          Q (em h0L hLL a) k : ℚ) : ℝ) * V k =
          (((1 : Matrix (J κ L) (J κ L) ℚ) (em h0L hLL a) k : ℚ) : ℝ) * V k -
            (Q (em h0L hLL a) k : ℝ) * V k := by
        intro k
        rw [Rat.cast_sub, sub_mul]
      rw [sum_congr rfl fun k _ => h2 k, sum_sub_distrib]
      congr 1
      symm
      rw [sum_eq_single (em h0L hLL a)]
      · rw [Matrix.one_apply_eq, Rat.cast_one, one_mul]
      · intro k _ hk
        rw [Matrix.one_apply_ne (Ne.symm hk), Rat.cast_zero, zero_mul]
      · intro h
        exact absurd (mem_univ _) h
    have h3 : rm P' * (rm S2)ᵀ = (rm S2)ᵀ := by
      have h4 : P' * S2ᵀ = S2ᵀ := by
        have h5 := congrArg Matrix.transpose hP'S
        rw [Matrix.transpose_mul, hP's] at h5
        exact h5
      have h6 : (rm S2)ᵀ = rm S2ᵀ := rfl
      rw [h6, ← rm_mul, h4]
    rw [h1, Matrix.mulVec_mulVec, h3]
  set W := pv V 0 L with hW
  set f := pv (F V) 0 L with hf
  set f' := rm P' *ᵥ W with hf'
  have hcard : (Fintype.card (κ 0 ⊕ κ L) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN'
  have hWf : ∀ b, |(W - f) b| ≤ (K1 : ℝ) * H := fun b => hslowp h0L hLL b
  have hf'f : f' - f = rm P' *ᵥ (W - f) := by
    rw [Matrix.mulVec_sub, hfix, hf']
  have hdiff : ∀ b, |(f' - f) b| ≤ (N : ℝ) * (K2 * (K1 * H)) := by
    intro b
    rw [hf'f]
    refine (mulVec_bound P' hK2R (fun i j => BH_abs (hP'h2 i j)) hWf b).trans ?_
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  /- The effective curvature at the endpoints. -/
  have hiso2 : sk (CD T 0 L) f f' = 0 := by
    have h1 := sk_isotropic hP's hP'iso f W
    rw [hfix] at h1
    exact h1
  have hchg := eff_change (LD T r 0 L) (CD T 0 L) W f f' hiso2
  have hskb := sk_bound (CD T 0 L) (c := (H : ℝ)) (by linarith) (by positivity) (by positivity)
    (CD_bound T (hC 0 (Nat.zero_le L)) (hC L le_rfl)) hdiff hWf
  have hskb' : (Fintype.card (κ 0 ⊕ κ L) : ℝ) ^ 2 *
      ((N : ℝ) * (K2 * (K1 * H)) * (H * (K1 * H))) ≤
      (N : ℝ) ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2)
      (by positivity)).trans (le_of_eq ?_)
    ring
  -- the final height dominates each requirement
  have hHf : (pathH L N H : ℝ) =
      (L : ℝ) * ((H : ℝ) + (N : ℝ) ^ 2 * (H * ((1 + K1) * (H * H)))) +
        (N : ℝ) ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) +
        (1 + (N : ℝ) * K2) * (K1 * H) + 2 * K2 := by
    have h1 : pathH L N H = L * (H + N ^ 2 * (H * ((1 + K1) * (H * H)))) +
        N ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) + (1 + N * K2) * (K1 * H) + 2 * K2 := rfl
    rw [h1]
    push_cast
    ring
  have t1 : (0 : ℝ) ≤ (L : ℝ) * ((H : ℝ) + (N : ℝ) ^ 2 * (H * ((1 + K1) * (H * H)))) := by
    positivity
  have t2 : (0 : ℝ) ≤ (N : ℝ) ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) := by positivity
  have t3 : (0 : ℝ) ≤ (1 + (N : ℝ) * K2) * (K1 * H) := by positivity
  have hK2le : 2 * K2 ≤ pathH L N H := by
    have h1 : pathH L N H = L * (H + N ^ 2 * (H * ((1 + K1) * (H * H)))) +
        N ^ 3 * (H * (H * (H * (K1 * (K1 * K2))))) + (1 + N * K2) * (K1 * H) + 2 * K2 := rfl
    rw [h1]
    exact Nat.le_add_left _ _
  have hmain : Split (CD T 0 L) W (LD T r 0 L) (pathH L N H) := by
    refine ⟨P', hP's, hP'i, hP'iso, fun i j => (hP'h2 i j).mono (by omega),
      fun i j => (BH_one_sub hP'h2 i j).mono hK2le, fun b => ?_, ?_⟩
    · have k1 := abs_le.mp (hWf b)
      have k2 := abs_le.mp (hdiff b)
      have k3 : (W - rm P' *ᵥ W) b = (W - f) b - (f' - f) b := by
        show W b - f' b = (W b - f b) - (f' b - f b)
        ring
      have k4 : (1 + (N : ℝ) * K2) * (K1 * H) = K1 * H + (N : ℝ) * (K2 * (K1 * H)) := by ring
      rw [k3, hHf]
      exact abs_le.mpr ⟨by linarith [k1.1, k2.2], by linarith [k1.2, k2.1]⟩
    · have k1 := abs_le.mp hsum
      have k2 := abs_le.mp hskb
      show |eff (LD T r 0 L) (CD T 0 L) W f'| ≤ _
      rw [hHf]
      exact abs_le.mpr ⟨by linarith [k1.1, k2.1], by linarith [k1.2, k2.2]⟩
  have hWj : W = Sum.elim (r • (T 0).θ) (r • (T L).θ) := pv_joint T r h0L hLL
  rw [hWj] at hmain
  exact hmain

end Main

end

end OpenAI086.Manuscript.TagPath

#print axioms OpenAI086.Manuscript.TagPath.path_endpoints
#print axioms OpenAI086.Manuscript.TagPath.log_pathH
