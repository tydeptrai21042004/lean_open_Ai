import OpenAI086.Manuscript.Cramer

/-!
# Lemma 8.2 of the manuscript (pp. 67-68)

* `exceptional_blocks`: a primary is exceptional in at most `4 d` blocks of a path,
  where `d` is the dimension of its parameter vector `Θ`.
* `tiny_of_mem`: at a nonexceptional block every vector of height at most `H` in the
  rational span of the tiny vectors is itself tiny.

The paper covers the logarithms of the evaluations by `d` packets (Lemma 3.5) and
counts block starts near each packet.  Here one block in four is considered: the
witnesses of two such blocks are separated by the factor that forces linear
independence (`separated_card`, the argument of Lemma 3.5), so there are at most `d`
of them in each residue class.  The hypothesis `(d C + 1) T² ≤ 2^K` is the condition
`K ≥ W + 2 log₂ T` of p. 67.
-/

namespace OpenAI086.Manuscript.Tiny

open Finset Cramer
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I]

/-- The evaluation `a · Θ`. -/
def ev (Θ : I → ℝ) (a : I → ℚ) : ℝ := ∑ i, (a i : ℝ) * Θ i

theorem ev_comb {V : Type*} [AddCommGroup V] [Module ℚ V] (φ : V →ₗ[ℚ] (I → ℚ))
    (Θ : I → ℝ) {n : ℕ} (b : Fin n → ℚ) (w : Fin n → V) :
    ev Θ (φ (∑ j, b j • w j)) = ∑ j, (b j : ℝ) * ev Θ (φ (w j)) := by
  have h : ∀ i, φ (∑ j, b j • w j) i = ∑ j, b j * φ (w j) i := by
    intro i
    rw [map_sum, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrFun (map_smul φ (b j) (w j)) i
  unfold ev
  calc ∑ i, ((φ (∑ j, b j • w j) i : ℚ) : ℝ) * Θ i
      = ∑ i, ∑ j, (b j : ℝ) * ((φ (w j) i : ℝ) * Θ i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [h i]
        push_cast
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ i, (b j : ℝ) * ((φ (w j) i : ℝ) * Θ i) := sum_comm
    _ = ∑ j, (b j : ℝ) * ∑ i, (φ (w j) i : ℝ) * Θ i :=
        sum_congr rfl fun j _ => (mul_sum _ _ _).symm

/-- A combination with at most `d` coefficients of size at most `C`. -/
theorem comb_bound {n d : ℕ} (hn : n ≤ d) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (b : Fin n → ℚ) (x : Fin n → ℝ) (hb : ∀ j, |(b j : ℝ)| ≤ C) (hx : ∀ j, |x j| ≤ t) :
    |∑ j, (b j : ℝ) * x j| ≤ (d : ℝ) * C * t := by
  have hn' : (n : ℝ) ≤ d := by exact_mod_cast hn
  calc |∑ j, (b j : ℝ) * x j| ≤ ∑ j, |(b j : ℝ) * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, C * t := sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hb j) (hx j) (abs_nonneg _) hC
    _ = (n : ℝ) * (C * t) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (C * t) := mul_le_mul_of_nonneg_right hn' (mul_nonneg hC ht)
    _ = (d : ℝ) * C * t := by ring

/-- The separation factor that forces independence. -/
def sepC (I : Type*) [Fintype I] (H : ℕ) : ℝ :=
  (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) + 1

/-- **Separated evaluations are independent** (the core of Lemma 3.5): vectors of height
at most `H` whose nonzero evaluations increase by factors above `sepC` number at most
the dimension. -/
theorem separated_card {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) (v : ℕ → I → ℚ) (s : Finset ℕ) :
    (∀ i ∈ s, VH H (v i)) → (∀ i ∈ s, 0 < |ev Θ (v i)|) →
    (∀ i ∈ s, ∀ j ∈ s, i < j → sepC I H * |ev Θ (v i)| < |ev Θ (v j)|) →
    s.card ≤ Fintype.card I := by
  intro h1 h2 h3
  have key : s.card ≤ Module.finrank ℚ (Submodule.span ℚ (v '' (s : Set ℕ))) := by
    revert h1 h2 h3
    induction s using Finset.induction_on_max with
    | empty =>
      intro _ _ _
      rw [card_empty]
      exact Nat.zero_le _
    | insert a s hmax ih =>
      intro h1 h2 h3
      have ha : a ∉ s := fun h => lt_irrefl _ (hmax a h)
      have ih' := ih (fun i hi => h1 i (mem_insert_of_mem hi))
        (fun i hi => h2 i (mem_insert_of_mem hi))
        (fun i hi j hj => h3 i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      have hnot : v a ∉ Submodule.span ℚ (v '' (s : Set ℕ)) := by
        intro hmem
        obtain ⟨n, w, b, q, c, hn, hw, hsum, _, _, _, hb⟩ :=
          bounded_combination (LinearMap.id : (I → ℚ) →ₗ[ℚ] (I → ℚ)) (fun _ _ h => h) hH
            (v '' (s : Set ℕ)) (by
              rintro _ ⟨i, hi, rfl⟩
              exact h1 i (mem_insert_of_mem (mem_coe.mp hi)))
            (h1 a (mem_insert_self _ _)) hmem
        have hX := h2 a (mem_insert_self _ _)
        have hC0 : (0 : ℝ) ≤ (cst (Fintype.card I) H : ℝ) := Nat.cast_nonneg _
        have hM : 0 < sepC I H := by
          have : (0 : ℝ) ≤ (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) :=
            mul_nonneg (Nat.cast_nonneg _) hC0
          unfold sepC
          linarith
        -- every earlier evaluation is below `X / sepC`
        have hsmall : ∀ j, |ev Θ (w j)| ≤ |ev Θ (v a)| / sepC I H := by
          intro j
          obtain ⟨i, hi, hiw⟩ := hw j
          have hi' := mem_coe.mp hi
          have h := h3 i (mem_insert_of_mem hi') a (mem_insert_self _ _) (hmax i hi')
          rw [← hiw, le_div_iff₀ hM, mul_comm]
          exact h.le
        have hb' : ∀ j, |(b j : ℝ)| ≤ (cst (Fintype.card I) H : ℝ) := by
          intro j
          exact_mod_cast hb j
        have e : ev Θ (v a) = ∑ j, (b j : ℝ) * ev Θ (w j) := by
          have h := ev_comb (LinearMap.id : (I → ℚ) →ₗ[ℚ] (I → ℚ)) Θ b w
          rw [hsum] at h
          exact h
        have hle : |∑ j, (b j : ℝ) * ev Θ (w j)| ≤ (Fintype.card I : ℝ) *
            (cst (Fintype.card I) H : ℝ) * (|ev Θ (v a)| / sepC I H) :=
          comb_bound hn hC0 (div_nonneg hX.le hM.le) b (fun j => ev Θ (w j)) hb' hsmall
        rw [← e] at hle
        -- `sepC * X ≤ (sepC - 1) * X`
        have hmul := mul_le_mul_of_nonneg_left hle hM.le
        have e2 : sepC I H * ((Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) *
            (|ev Θ (v a)| / sepC I H)) =
            (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) * |ev Θ (v a)| := by
          have e0 : sepC I H * ((Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) *
              (|ev Θ (v a)| / sepC I H)) = (sepC I H * (sepC I H)⁻¹) *
              ((Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) * |ev Θ (v a)|) := by
            rw [div_eq_mul_inv]
            ring
          rw [e0, mul_inv_cancel₀ hM.ne', one_mul]
        rw [e2] at hmul
        have e3 : sepC I H * |ev Θ (v a)| =
            (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) * |ev Θ (v a)| +
              |ev Θ (v a)| := by
          unfold sepC
          ring
        linarith
      have hsub : v '' (s : Set ℕ) ⊆ v '' ((insert a s : Finset ℕ) : Set ℕ) :=
        Set.image_mono fun i hi => mem_coe.mpr (mem_insert_of_mem (mem_coe.mp hi))
      have hlt : Submodule.span ℚ (v '' (s : Set ℕ)) <
          Submodule.span ℚ (v '' ((insert a s : Finset ℕ) : Set ℕ)) := by
        refine lt_of_le_of_ne (Submodule.span_mono hsub) fun he => hnot ?_
        rw [he]
        exact Submodule.subset_span ⟨a, mem_coe.mpr (mem_insert_self _ _), rfl⟩
      have hrank := Submodule.finrank_lt_finrank_of_lt hlt
      rw [card_insert_of_notMem ha]
      omega
  refine key.trans ((Submodule.finrank_le _).trans ?_)
  rw [Module.finrank_fintype_fun_eq_card]

/-! ### The gap and the tiny space -/

/-- The nonexceptional alternative (23). -/
def Gap (H : ℕ) (T rv rt : ℝ) (Θ : I → ℝ) : Prop :=
  ∀ a : I → ℚ, VH H a → |ev Θ a| ≤ T⁻¹ / rv ∨ T / rt ≤ |ev Θ a|

/-- `K_rat`: the rational span of the tiny vectors of height at most `H`. -/
def tinySpan {V : Type*} [AddCommGroup V] [Module ℚ V] (φ : V →ₗ[ℚ] (I → ℚ))
    (H : ℕ) (T rv : ℝ) (Θ : I → ℝ) : Submodule ℚ V :=
  Submodule.span ℚ {a | VH H (φ a) ∧ |ev Θ (φ a)| ≤ T⁻¹ / rv}

theorem mem_tinySpan {V : Type*} [AddCommGroup V] [Module ℚ V] {φ : V →ₗ[ℚ] (I → ℚ)}
    {H : ℕ} {T rv : ℝ} {Θ : I → ℝ} {a : V} (h1 : VH H (φ a))
    (h2 : |ev Θ (φ a)| ≤ T⁻¹ / rv) : a ∈ tinySpan φ H T rv Θ := by
  unfold tinySpan
  exact Submodule.subset_span ⟨h1, h2⟩

/-- **Lemma 8.2, second assertion.** -/
theorem tiny_of_mem {V : Type*} [AddCommGroup V] [Module ℚ V] (φ : V →ₗ[ℚ] (I → ℚ))
    (hφ : Function.Injective φ) {H : ℕ} (hH : 1 ≤ H) {T rv rt : ℝ} {Θ : I → ℝ}
    (hrt : 0 < rt) (hrv : rt ≤ rv) (hT : sepC I H ≤ T) (hgap : Gap H T rv rt Θ) {a : V}
    (ha : VH H (φ a)) (hmem : a ∈ tinySpan φ H T rv Θ) : |ev Θ (φ a)| ≤ T⁻¹ / rv := by
  have hC0 : (0 : ℝ) ≤ (cst (Fintype.card I) H : ℝ) := Nat.cast_nonneg _
  have hdC : (0 : ℝ) ≤ (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) hC0
  have hT' : (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) + 1 ≤ T := hT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hrv0 : 0 < rv := hrt.trans_le hrv
  have ht0 : 0 < T⁻¹ / rv := div_pos (inv_pos.mpr hT0) hrv0
  obtain ⟨n, w, b, q, c, hn, hw, hsum, _, _, _, hb⟩ :=
    bounded_combination φ hφ hH _ (fun v hv => hv.1) ha hmem
  have hb' : ∀ j, |(b j : ℝ)| ≤ (cst (Fintype.card I) H : ℝ) := by
    intro j
    exact_mod_cast hb j
  have hle : |∑ j, (b j : ℝ) * ev Θ (φ (w j))| ≤ (Fintype.card I : ℝ) *
      (cst (Fintype.card I) H : ℝ) * (T⁻¹ / rv) :=
    comb_bound hn hC0 ht0.le b (fun j => ev Θ (φ (w j))) hb' fun j => (hw j).2
  rw [← ev_comb φ Θ b w, hsum] at hle
  rcases hgap (φ a) ha with h | h
  · exact h
  · exfalso
    have h1 : (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) * (T⁻¹ / rv) <
        T * (T⁻¹ / rv) := mul_lt_mul_of_pos_right (by linarith) ht0
    have h2 : T * (T⁻¹ / rv) = rv⁻¹ := by
      rw [← mul_div_assoc, mul_inv_cancel₀ hT0.ne', one_div]
    have h3 : rv⁻¹ ≤ rt⁻¹ := inv_anti₀ hrt hrv
    have h4 : rt⁻¹ ≤ T / rt := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (inv_nonneg.mpr hrt.le) hT1
    linarith

/-! ### The number of exceptional blocks -/

/-- The length of an interval at depth `s`. -/
def scale (r0 : ℝ) (s : ℤ) : ℝ := r0 * (2 : ℝ) ^ (-s)

theorem scale_pos {r0 : ℝ} (h : 0 < r0) (s : ℤ) : 0 < scale r0 s :=
  mul_pos h (zpow_pos two_pos _)

/-- Moving at least `K` depths down divides the length by at least `2^K`. -/
theorem scale_ratio {r0 : ℝ} (h : 0 < r0) (K : ℕ) {s t : ℤ} (hst : s + K ≤ t) :
    (2 : ℝ) ^ K * scale r0 t ≤ scale r0 s := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have e : (2 : ℝ) ^ K * scale r0 t = r0 * (2 : ℝ) ^ ((K : ℤ) + -t) := by
    unfold scale
    rw [zpow_add₀ h2, zpow_natCast]
    ring
  rw [e]
  unfold scale
  exact mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ one_le_two (by omega)) h.le

/-- **Lemma 8.2, first assertion.**  The blocks start at `b₀ + i K`; block `i` uses the
depths `v = b - 2K` and `t = b + K`. -/
theorem exceptional_blocks {H : ℕ} (hH : 1 ≤ H) (Θ : I → ℝ) {r0 T : ℝ} (hr0 : 0 < r0)
    (hT : 0 < T) (b0 : ℤ) (K : ℕ) (hK : sepC I H * T ^ 2 ≤ 2 ^ K) (m : ℕ) :
    ((range m).filter fun i : ℕ => ¬ Gap H T (scale r0 (b0 + i * K - 2 * K))
      (scale r0 (b0 + i * K + K)) Θ).card ≤ 4 * Fintype.card I := by
  set X := (range m).filter fun i : ℕ => ¬ Gap H T (scale r0 (b0 + i * K - 2 * K))
      (scale r0 (b0 + i * K + K)) Θ with hX
  -- a witness for every exceptional block
  have hwit : ∀ i : ℕ, ∃ a : I → ℚ, i ∈ X → VH H a ∧
      T⁻¹ / scale r0 (b0 + i * K - 2 * K) < |ev Θ a| ∧
        |ev Θ a| < T / scale r0 (b0 + i * K + K) := by
    intro i
    by_cases hi : i ∈ X
    · have h := (mem_filter.mp hi).2
      unfold Gap at h
      push_neg at h
      obtain ⟨a, h1, h2, h3⟩ := h
      exact ⟨a, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose a ha using hwit
  -- one residue class
  have hclass : ∀ ρ ∈ range 4, (X.filter fun i => i % 4 = ρ).card ≤ Fintype.card I := by
    intro ρ _
    refine separated_card hH Θ a _ ?_ ?_ ?_
    · intro i hi
      exact (ha i (mem_filter.mp hi).1).1
    · intro i hi
      refine lt_trans ?_ (ha i (mem_filter.mp hi).1).2.1
      exact div_pos (inv_pos.mpr hT) (scale_pos hr0 _)
    · intro i hi j hj hij
      obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
      obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
      have h4 : i + 4 ≤ j := by omega
      have h4' : (i : ℤ) + 4 ≤ (j : ℤ) := by exact_mod_cast h4
      have hKz : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg _
      have hprod : ((i : ℤ) + 4) * K ≤ (j : ℤ) * K := mul_le_mul_of_nonneg_right h4' hKz
      have hst : (b0 + i * K + K) + K ≤ b0 + (j : ℤ) * K - 2 * K := by linarith
      have hratio := scale_ratio hr0 K hst
      have hvi := (ha i hi1).2.2
      have hvj := (ha j hj1).2.1
      set ri := scale r0 (b0 + i * K + K)
      set rj := scale r0 (b0 + (j : ℤ) * K - 2 * K)
      have hri : 0 < ri := scale_pos hr0 _
      have hrj : 0 < rj := scale_pos hr0 _
      have hM : 0 < sepC I H := by
        have h : (0 : ℝ) ≤ (Fintype.card I : ℝ) * (cst (Fintype.card I) H : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        unfold sepC
        linarith
      have h5 : sepC I H * T ^ 2 * rj ≤ ri :=
        (mul_le_mul_of_nonneg_right hK hrj.le).trans hratio
      have h6 : sepC I H * (T / ri) ≤ T⁻¹ / rj := by
        rw [← mul_div_assoc, div_le_div_iff₀ hri hrj]
        have h7 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr hT.le)
        have h8 : T⁻¹ * (sepC I H * T ^ 2 * rj) = sepC I H * T * rj := by
          have e0 : T⁻¹ * (sepC I H * T ^ 2 * rj) = (T⁻¹ * T) * (sepC I H * T * rj) := by ring
          rw [e0, inv_mul_cancel₀ hT.ne', one_mul]
        rw [h8] at h7
        exact h7
      exact ((mul_lt_mul_of_pos_left hvi hM).trans_le h6).trans hvj
  have hmaps : (X : Set ℕ).MapsTo (fun i => i % 4) ((range 4 : Finset ℕ) : Set ℕ) := by
    intro i _
    exact mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rw [card_eq_sum_card_fiberwise hmaps]
  have h := sum_le_card_nsmul (range 4) (fun ρ => (X.filter fun i => i % 4 = ρ).card)
    (Fintype.card I) hclass
  rw [card_range, smul_eq_mul] at h
  exact h

end

end OpenAI086.Manuscript.Tiny

#print axioms OpenAI086.Manuscript.Tiny.separated_card
#print axioms OpenAI086.Manuscript.Tiny.tiny_of_mem
#print axioms OpenAI086.Manuscript.Tiny.exceptional_blocks
