import OpenAI086.Manuscript.Lemma45
import OpenAI086.Manuscript.Lemma412

/-!
# Lemma 4.5 (progression separation) for a pair of atoms (pp. 20–21)

* `atomA_cx`, `atomB_cx`, `atomT_cx`: the three factors are atoms, of complexity at most
  `facC d H n` when the Fourier index lies in the dyadic shell `n`;
* `eval_le_five`: each factor has supremum norm at most `5^d`;
* `Quasi.*`: closure of quasipolynomial bounds under powers with exponent `O(1 + log H)`;
* `mass_quasi`, `facC_quasi`: the constants are quasipolynomial in `H`;
* `pair_shell`: combining two shell decompositions;
* **`lemma_4_5`**: the statement of the paper for the product of two atoms in distinct slots.
-/

namespace OpenAI086.Manuscript

open Finset
open scoped Real BigOperators

noncomputable section

/-! ### Quasipolynomial bookkeeping -/

namespace Quasi

theorem nat_le_qp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : (n : ℝ) ≤ qp n x := by
  have h1 : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have h2 : (1 : ℝ) ≤ (1 + x) ^ n := one_le_pow₀ (by linarith)
  calc (n : ℝ) = n * 1 := (mul_one _).symm
    _ ≤ n * (1 + x) ^ n := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

theorem self_le_qp {x : ℝ} : x ≤ qp 1 x := by
  unfold qp
  rw [Nat.cast_one, one_mul, pow_one]
  linarith [Real.add_one_le_exp (1 + x)]

theorem le_qp_log {H : ℕ} (hH : 1 ≤ H) : (H : ℝ) ≤ qp 1 (Real.log H) := by
  have h0 : (0 : ℝ) < H := by exact_mod_cast hH
  unfold qp
  rw [Nat.cast_one, one_mul, pow_one]
  calc (H : ℝ) = Real.exp (Real.log H) := (Real.exp_log h0).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem add_le_qp {a b x : ℝ} {C C' : ℕ} (hx : 0 ≤ x) (ha : a ≤ qp C x) (hb : b ≤ qp C' x) :
    a + b ≤ qp (2 + C + C') x := by
  have h1 := one_le_qp C hx
  have h2 := one_le_qp C' hx
  have h3 : a + b ≤ (2 : ℕ) * qp C x * qp C' x := by
    push_cast
    nlinarith
  exact h3.trans (mul_le_qp hx (mul_le_qp hx (nat_le_qp 2 hx) (qp_pos C x).le le_rfl)
    (qp_pos C' x).le le_rfl)

/-- **Closed under powers with exponent at most `m (1+x)`.** -/
theorem pow_le_qp {f x : ℝ} {C m n : ℕ} (hx : 0 ≤ x) (hf0 : 0 ≤ f) (hf : f ≤ qp C x)
    (hn : (n : ℝ) ≤ m * (1 + x)) : f ^ n ≤ qp (m * C + C + 1) x := by
  calc f ^ n ≤ qp C x ^ n := pow_le_pow_left₀ hf0 hf n
    _ = Real.exp (n * (C * (1 + x) ^ C)) := by
        unfold qp
        rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h1 : 0 ≤ (C : ℝ) * (1 + x) ^ C := by positivity
        calc (n : ℝ) * (C * (1 + x) ^ C) ≤ m * (1 + x) * (C * (1 + x) ^ C) :=
              mul_le_mul_of_nonneg_right hn h1
          _ = ((m * C : ℕ) : ℝ) * (1 + x) ^ (C + 1) := by
              rw [Nat.cast_mul, pow_succ]
              ring
          _ ≤ _ := exponent_mono (by omega) (by omega) hx

end Quasi

namespace Chart

open Quasi

/-! ### The factors are atoms -/

section Factors

variable {ι : Type*} [Fintype ι]

theorem bh_ratio {m n : ℤ} {K : ℕ} (hn : n ≠ 0) (hm : |m| ≤ K) (hn' : |n| ≤ K) :
    Cramer.BH K ((m : ℚ) / (n : ℚ)) := by
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨-m, n.natAbs, by omega, ?_, by rwa [abs_neg], ?_⟩
    · have := Int.natCast_natAbs n
      omega
    · have e : ((n.natAbs : ℕ) : ℚ) = -(n : ℚ) := by
        have h1 : ((n.natAbs : ℕ) : ℤ) = -n := by omega
        exact_mod_cast h1
      rw [e, Int.cast_neg, neg_div_neg_eq]
  · refine ⟨m, n.natAbs, by omega, ?_, hm, ?_⟩
    · have := Int.natCast_natAbs n
      omega
    · have e : ((n.natAbs : ℕ) : ℚ) = (n : ℚ) := by
        have h1 : ((n.natAbs : ℕ) : ℤ) = n := by omega
        exact_mod_cast h1
      rw [e]

theorem alA_height {i a b : ℤ} (hab : a ≠ b) (hba : |b - a| ≤ 3) (hib : |i - b| ≤ 3) :
    Cramer.BH 9 (-alA i a b) :=
  bh_neg ((bh_ratio (K := 3) (m := i - b) (sub_ne_zero.2 hab.symm) (by exact_mod_cast hib)
    (by exact_mod_cast hba)).mono (by norm_num))

theorem alB_height {i a b : ℤ} (hab : a ≠ b) (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) :
    Cramer.BH 9 (-alB i a b) :=
  bh_neg ((bh_ratio (K := 3) (m := a - i) (sub_ne_zero.2 hab.symm)
    (by rw [abs_sub_comm]; exact_mod_cast hia) (by exact_mod_cast hba)).mono (by norm_num))

theorem alS_height {i a b : ℤ} (hia : |i - a| ≤ 3) (hib : |i - b| ≤ 3) :
    Cramer.BH 9 (alS i a b) := by
  refine ⟨(i - a) * (i - b), 1, one_pos, by norm_num, ?_, ?_⟩
  · rw [abs_mul]
    calc |i - a| * |i - b| ≤ 3 * 3 := mul_le_mul hia hib (abs_nonneg _) (by norm_num)
      _ = ((9 : ℕ) : ℤ) := by norm_num
  · unfold alS
    rw [Nat.cast_one, div_one]

/-- The derivative bound for a separated amplitude; `K` dominates the frequency. -/
theorem wave_gev {g : ℕ} (hg : 5 ≤ g) (p : ι → ℤ) {K : ℝ} (hK : 1 ≤ K)
    (hp : ∑ j, |(p j : ℝ)| ≤ K) :
    Gev g (4 * cutC (Fintype.card ι) * (7 * K)) (wave p) := by
  set ℓ : (ι → ℝ) →L[ℝ] ℝ := ∑ j, ((p j : ℝ) / 8) • ContinuousLinearMap.proj j with hℓ
  have hap : ∀ w : ι → ℝ, ℓ w = ∑ j, (p j : ℝ) * (w j / 8) := by
    intro w
    rw [hℓ, ContinuousLinearMap.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    show (p j : ℝ) / 8 * w j = _
    ring
  have hn : ‖ℓ‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w => ?_
    rw [hap, Real.norm_eq_abs]
    calc |∑ j, (p j : ℝ) * (w j / 8)| ≤ ∑ j, |(p j : ℝ) * (w j / 8)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(p j : ℝ)| * ‖w‖ := sum_le_sum fun j _ => by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          have h1 : |w j| ≤ ‖w‖ := norm_le_pi_norm w j
          have h2 := norm_nonneg w
          linarith
      _ = (∑ j, |(p j : ℝ)|) * ‖w‖ := (sum_mul _ _ _).symm
      _ ≤ K * ‖w‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have h := (bump_gev (ι := ι) hg).mul (by omega) (one_le_cutC _) (by linarith)
    (ep_linear (by omega) ℓ hK hn 0)
  have e : (fun w : ι → ℝ => bump w * ep (ℓ w + 0)) = wave p := by
    funext w
    rw [add_zero, hap]
    rfl
  rwa [e] at h

/-- General form: an atom with the matrix `q C`, `q` of height nine, and a separated amplitude. -/
theorem factor_cx {g H H' : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {ψ : Atom ι} {q : ℚ}
    (hq : Cramer.BH 9 q) (hC : ψ.C = q • φ.C) (p : ι → ℤ) (hχ : ψ.χ = wave p) (hc : ψ.c = 1)
    {K : ℝ} (hK : 1 ≤ K) (hp : ∑ j, |(p j : ℝ)| ≤ K) (h9 : 9 * H ≤ H')
    (hK' : 4 * cutC (Fintype.card ι) * (7 * K) ≤ H') : Cx g H' ψ := by
  have hb := hφ.base
  have hc0 := one_le_cutC (Fintype.card ι)
  have hHH' : H ≤ H' := by omega
  have h2 : (2 : ℝ) ≤ H' := by exact_mod_cast (by omega : 2 ≤ H')
  refine ⟨by omega, (hφ.mono hHH').dim, fun i j => ?_, ?_, ?_, by rw [hc, norm_one]⟩
  · rw [hC]
    exact (bh_mul hq (hφ.height i j)).mono h9
  · rw [hχ]
    exact fun w hw j => (wave_supp p w hw j).trans h2
  · rw [hχ]
    exact (wave_gev hg p hK hp).mono (by positivity) hK'

/-- The complexity of a factor in the shell `n`. -/
def facC (d H n : ℕ) : ℕ := 9 * H + 28 * 144000000 ^ d * (1 + d * 2 ^ (n + 1))

theorem cutC_eq (d : ℕ) : cutC d = ((144000000 ^ d : ℕ) : ℝ) := by
  unfold cutC
  push_cast
  norm_num

/-- Restricting a shell index to one block. -/
theorem shell_freq {D n : ℕ} (v : V2367Shell D n) (e : ι → Fin D) :
    ∑ j, |((v.1 (e j) : ℤ) : ℝ)| ≤ 1 + (Fintype.card ι : ℝ) * 2 ^ (n + 1) := by
  have h : ∀ j, |((v.1 (e j) : ℤ) : ℝ)| ≤ 2 ^ (n + 1) := by
    intro j
    have h1 := (v2367_coordinate_bound v (e j)).le
    have h2 : |((v.1 (e j) : ℤ) : ℝ)| = (((v.1 (e j)).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h2]
    exact_mod_cast h1
  calc ∑ j, |((v.1 (e j) : ℤ) : ℝ)| ≤ ∑ _j : ι, (2 : ℝ) ^ (n + 1) := sum_le_sum fun j _ => h j
    _ = (Fintype.card ι : ℝ) * 2 ^ (n + 1) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := by linarith

theorem shell_factor {g H D n : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {ψ : Atom ι} {q : ℚ}
    (hq : Cramer.BH 9 q) (hC : ψ.C = q • φ.C) (v : V2367Shell D n) (e : ι → Fin D)
    (hχ : ψ.χ = wave fun j => v.1 (e j)) (hc : ψ.c = 1) :
    Cx g (facC (Fintype.card ι) H n) ψ := by
  have h0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * 2 ^ (n + 1) := by positivity
  refine factor_cx hg hφ hq hC _ hχ hc (by linarith) (shell_freq v e) (Nat.le_add_right _ _) ?_
  rw [cutC_eq]
  unfold facC
  push_cast
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  linarith

variable {g H n : ℕ} {φ : Atom ι} {i a b : ℤ}

theorem atomA_cx (hg : 5 ≤ g) (hφ : Cx g H φ) (hab : a ≠ b) (hba : |b - a| ≤ 3)
    (hib : |i - b| ≤ 3) (ki : ι → ℤ) (v : V2367Shell (Fintype.card (T3 ι) + 1) n) :
    Cx g (facC (Fintype.card ι) H n) (atomA φ i a b ki fun j => v.1 (emb (inA j))) :=
  shell_factor hg hφ (alA_height hab hba hib) rfl v (fun j => emb (inA j)) rfl rfl

theorem atomB_cx (hg : 5 ≤ g) (hφ : Cx g H φ) (hab : a ≠ b) (hba : |b - a| ≤ 3)
    (hia : |i - a| ≤ 3) (ki kb : ι → ℤ) (v : V2367Shell (Fintype.card (T3 ι) + 1) n) :
    Cx g (facC (Fintype.card ι) H n) (atomB φ i a b ki kb fun j => v.1 (emb (inB j))) :=
  shell_factor hg hφ (alB_height hab hba hia) rfl v (fun j => emb (inB j)) rfl rfl

theorem atomT_cx (hg : 5 ≤ g) (hφ : Cx g H φ) (hia : |i - a| ≤ 3) (hib : |i - b| ≤ 3)
    (v : V2367Shell (Fintype.card (T3 ι) + 1) n) :
    Cx g (facC (Fintype.card ι) H n) (atomT φ i a b fun j => v.1 (emb (inT j))) :=
  shell_factor hg hφ (alS_height hia hib) rfl v (fun j => emb (inT j)) rfl rfl

/-! ### Supremum norms -/

theorem st_norm (x : ℝ) : ‖st x‖ ≤ 1 := by
  unfold st
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem bump_norm (w : ι → ℝ) : ‖bump w‖ ≤ 1 := by
  unfold bump
  rw [norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  unfold bump0
  rw [norm_mul]
  exact mul_le_one₀ (st_norm _) (norm_nonneg _) (st_norm _)

theorem wave_norm (p : ι → ℤ) (w : ι → ℝ) : ‖wave p w‖ ≤ 1 := by
  unfold wave
  rw [norm_mul, ep_norm, mul_one]
  exact bump_norm w

/-- A separated factor is bounded by `5^d`. -/
theorem eval_le_five {ψ : Atom ι} {p : ι → ℤ} (hχ : ψ.χ = wave p) (hc : ψ.c = 1) (y : ℝ) :
    ‖ψ.eval y‖ ≤ 5 ^ Fintype.card ι := by
  have hs : Supp ψ.χ ((2 : ℕ) : ℝ) := by
    rw [hχ, Nat.cast_ofNat]
    exact wave_supp p
  have h := eval_bound ψ hs zero_le_one (by rw [hχ]; exact wave_norm p) y
  rw [hc, norm_one, one_mul, mul_one] at h
  refine h.trans (le_of_eq ?_)
  norm_num

theorem sepTerm_norm (φ : Atom ι) (i a b : ℤ) (k : (ι → ℤ) × (ι → ℤ))
    (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ) (x t : ℝ) :
    ‖sepTerm φ i a b k ν x t‖ ≤ 125 ^ Fintype.card ι := by
  unfold sepTerm
  rw [norm_mul, norm_mul]
  have h5 : (0 : ℝ) ≤ 5 ^ Fintype.card ι := by positivity
  calc _ ≤ (5 : ℝ) ^ Fintype.card ι * (5 ^ Fintype.card ι * 5 ^ Fintype.card ι) :=
        mul_le_mul (eval_le_five rfl rfl _)
          (mul_le_mul (eval_le_five rfl rfl _) (eval_le_five rfl rfl _) (norm_nonneg _) h5)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h5
    _ = _ := by
        rw [← mul_pow, ← mul_pow]
        norm_num

end Factors

/-! ### The constants are quasipolynomial -/

/-- The mass constant for one atom, with tail power `q`: choices of `k`, the Fourier mass, and
the normalization of the three factors. -/
def massC (g q d H : ℕ) : ℝ :=
  (((2 * H + 11) ^ d : ℕ) : ℝ) ^ 2 * shellK g (ampC d H) (3 * d) q * 125 ^ d

theorem massC_nonneg (g q d : ℕ) {H : ℕ} (hH : 1 ≤ H) : 0 ≤ massC g q d H := by
  have h := gB_nonneg (g := g) (zero_le_one.trans (one_le_ampC d hH))
  have h1 := h 0
  have h2 := h (3 * d + 1 + q)
  unfold massC shellK
  positivity

theorem gB_quasi (g m : ℕ) : ∀ C : ℕ, ∃ C' : ℕ, ∀ {x A : ℝ} {p : ℕ}, 0 ≤ x → 0 ≤ A → A ≤ qp C x →
    (p : ℝ) + 1 ≤ m * (1 + x) → gB g A p ≤ qp C' x := by
  intro C
  refine ⟨g * m * (C + (m + 1)) + (C + (m + 1)) + 1, fun {x A p} hx hA hAC hp => ?_⟩
  have h1 : (p : ℝ) + 1 ≤ qp (m + 1) x := by
    refine hp.trans ?_
    refine mul_le_qp hx (nat_le_qp m hx) (by linarith) ?_
    unfold qp
    rw [Nat.cast_one, one_mul, pow_one]
    linarith [Real.add_one_le_exp (1 + x)]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
  have h2 : A * ((p : ℝ) + 1) ≤ qp (C + (m + 1)) x := mul_le_qp hx hAC hp0 h1
  show (A * ((p : ℝ) + 1)) ^ (g * (p + 1)) ≤ _
  refine pow_le_qp (m := g * m) hx (mul_nonneg hA hp0) h2 ?_
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)

/-- **The mass constant is quasipolynomial in `H`** (for a fixed tail power). -/
theorem mass_quasi (g q : ℕ) : ∃ C : ℕ, ∀ {d H : ℕ}, 2 ≤ H → (d : ℝ) ≤ Real.log H →
    massC g q d H ≤ qp C (Real.log H) := by
  -- the cutoffs and the amplitude
  set c₁ := 1 * 144000000 + 144000000 + 1 with hc₁
  set c₂ := 4 + (4 + (4 + (4 + c₁ + c₁) + c₁) + (c₁ + 5)) + (1 + 4) + 8 with hc₂
  obtain ⟨c₃, h₃⟩ := gB_quasi g (q + 5) c₂
  set c₄ := (q + 5) * 5 + 5 + 1 with hc₄
  set c₅ := (q + 5) * 2 + 2 + 1 with hc₅
  set c₆ := c₄ + (2 + c₃ + (c₃ + c₅)) with hc₆
  set c₇ := 1 * (2 + (2 + 1) + 11) + (2 + (2 + 1) + 11) + 1 with hc₇
  set c₈ := 1 * 125 + 125 + 1 with hc₈
  refine ⟨(c₇ + c₇) + c₆ + c₈, fun {d H} hH hd => ?_⟩
  set x := Real.log H with hx
  have hH1 : 1 ≤ H := by omega
  have hx0 : 0 ≤ x := (Nat.cast_nonneg d).trans hd
  have hd1 : (d : ℝ) ≤ ((1 : ℕ) : ℝ) * (1 + x) := by
    rw [Nat.cast_one, one_mul]
    linarith
  have hHq : (H : ℝ) ≤ qp 1 x := le_qp_log hH1
  have hcut0 : 0 ≤ cutC d := zero_le_one.trans (one_le_cutC d)
  have hcut : cutC d ≤ qp c₁ x := by
    have h := pow_le_qp (f := ((144000000 : ℕ) : ℝ)) hx0 (Nat.cast_nonneg _)
      (nat_le_qp 144000000 hx0) hd1
    rw [cutC_eq, Nat.cast_pow]
    exact h
  have n4 : (4 : ℝ) ≤ qp 4 x := by exact_mod_cast nat_le_qp 4 hx0
  have n5 : (5 : ℝ) ≤ qp 5 x := by exact_mod_cast nat_le_qp 5 hx0
  have n8 : (8 : ℝ) ≤ qp 8 x := by exact_mod_cast nat_le_qp 8 hx0
  have n2 : (2 : ℝ) ≤ qp 2 x := by exact_mod_cast nat_le_qp 2 hx0
  have n11 : (11 : ℝ) ≤ qp 11 x := by exact_mod_cast nat_le_qp 11 hx0
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have p1 : 0 ≤ 4 * cutC d * cutC d := by positivity
  have hampq : ampC d H ≤ qp c₂ x := by
    unfold ampC
    have e1 : 4 * cutC d * cutC d ≤ qp (4 + c₁ + c₁) x :=
      mul_le_qp hx0 (mul_le_qp hx0 n4 hcut0 hcut) hcut0 hcut
    have e2 : 4 * (4 * cutC d * cutC d) * cutC d ≤ qp (4 + (4 + c₁ + c₁) + c₁) x :=
      mul_le_qp hx0 (mul_le_qp hx0 n4 p1 e1) hcut0 hcut
    have e3 := mul_le_qp hx0 (mul_le_qp hx0 n4 (by positivity) e2) (by positivity)
      (mul_le_qp hx0 hcut (by norm_num) n5)
    have e4 := mul_le_qp hx0 (mul_le_qp hx0 n4 (by positivity) e3) (by positivity)
      (mul_le_qp hx0 hHq (by norm_num) n4)
    exact mul_le_qp hx0 e4 (by norm_num) n8
  have hamp0 : 0 ≤ ampC d H := zero_le_one.trans (one_le_ampC d hH1)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqx : 0 ≤ (q : ℝ) * x := mul_nonneg hq0 hx0
  -- the Fourier mass
  have hB0 : gB g (ampC d H) 0 ≤ qp c₃ x := by
    refine h₃ hx0 hamp0 hampq ?_
    push_cast
    nlinarith
  have hB1 : gB g (ampC d H) (3 * d + 1 + q) ≤ qp c₃ x := by
    refine h₃ hx0 hamp0 hampq ?_
    push_cast
    nlinarith
  have hexp5 : (5 : ℝ) ^ (3 * d + 1) ≤ qp c₄ x := by
    refine pow_le_qp (C := 5) (m := q + 5) hx0 (by norm_num) n5 ?_
    push_cast
    nlinarith
  have hexp2 : (2 : ℝ) ^ (3 * d + 1 + q) ≤ qp c₅ x := by
    refine pow_le_qp (C := 2) (m := q + 5) hx0 (by norm_num) n2 ?_
    push_cast
    nlinarith
  have hb0 := gB_nonneg (g := g) hamp0
  have b0 := hb0 0
  have b1 := hb0 (3 * d + 1 + q)
  have hshell : shellK g (ampC d H) (3 * d) q ≤ qp c₆ x := by
    unfold shellK
    exact mul_le_qp hx0 hexp5 (by positivity)
      (add_le_qp hx0 hB0 (mul_le_qp hx0 hB1 (by positivity) hexp2))
  have hshell0 : 0 ≤ shellK g (ampC d H) (3 * d) q := by
    unfold shellK
    positivity
  -- the integral choices
  have hcard : (((2 * H + 11) ^ d : ℕ) : ℝ) ≤ qp c₇ x := by
    rw [Nat.cast_pow]
    refine pow_le_qp (C := 2 + (2 + 1) + 11) (m := 1) hx0 (Nat.cast_nonneg _) ?_ hd1
    push_cast
    exact add_le_qp hx0 (mul_le_qp hx0 n2 hH0 hHq) n11
  have h125 : (125 : ℝ) ^ d ≤ qp c₈ x := by
    refine pow_le_qp (C := 125) (m := 1) hx0 (by norm_num) ?_ hd1
    exact_mod_cast nat_le_qp 125 hx0
  unfold massC
  rw [pow_two]
  exact mul_le_qp hx0 (mul_le_qp hx0 (mul_le_qp hx0 hcard (Nat.cast_nonneg _) hcard) hshell0
    hshell) (by positivity) h125

/-- **The complexity of a factor in the shell `n` is at most `D 2^n`**, `D` quasipolynomial. -/
theorem facC_quasi : ∃ C : ℕ, ∀ {d H : ℕ}, 2 ≤ H → (d : ℝ) ≤ Real.log H →
    ∀ n, (facC d H n : ℝ) ≤ qp C (Real.log H) * 2 ^ n := by
  set c₁ := 1 * 144000000 + 144000000 + 1 with hc₁
  refine ⟨2 + (9 + 1) + (28 + c₁ + (2 + 1 + (2 + 1))), fun {d H} hH hd n => ?_⟩
  set x := Real.log H with hx
  have hx0 : 0 ≤ x := (Nat.cast_nonneg d).trans hd
  have hd1 : (d : ℝ) ≤ ((1 : ℕ) : ℝ) * (1 + x) := by
    rw [Nat.cast_one, one_mul]
    linarith
  have hHq : (H : ℝ) ≤ qp 1 x := le_qp_log (by omega)
  have hcut := pow_le_qp (f := ((144000000 : ℕ) : ℝ)) hx0 (Nat.cast_nonneg _)
    (nat_le_qp 144000000 hx0) hd1
  have n9 : (9 : ℝ) ≤ qp 9 x := by exact_mod_cast nat_le_qp 9 hx0
  have n28 : (28 : ℝ) ≤ qp 28 x := by exact_mod_cast nat_le_qp 28 hx0
  have n2 : (2 : ℝ) ≤ qp 2 x := by exact_mod_cast nat_le_qp 2 hx0
  have n1 : (1 : ℝ) ≤ qp 1 x := one_le_qp 1 hx0
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdq : (d : ℝ) ≤ qp 1 x := hd.trans self_le_qp
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hbase : 9 * (H : ℝ) + 28 * ((144000000 : ℕ) : ℝ) ^ d * (1 + 2 * d) ≤
      qp (2 + (9 + 1) + (28 + c₁ + (2 + 1 + (2 + 1)))) x :=
    add_le_qp hx0 (mul_le_qp hx0 n9 hH0 hHq)
      (mul_le_qp hx0 (mul_le_qp hx0 n28 (by positivity) hcut) (by positivity)
        (add_le_qp hx0 n1 (mul_le_qp hx0 n2 hd0 hdq)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hbase (by positivity))
  have hE : (0 : ℝ) ≤ 28 * ((144000000 : ℕ) : ℝ) ^ d := by positivity
  have h3 : (1 : ℝ) + d * 2 ^ (n + 1) ≤ (1 + 2 * d) * 2 ^ n := by
    rw [pow_succ]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hE
  have h5 : 9 * (H : ℝ) ≤ 9 * H * 2 ^ n := le_mul_of_one_le_right (by positivity) h2n
  unfold facC
  push_cast at h4 ⊢
  linarith

/-! ### One atom, with normalized coefficients -/

section One

variable {ι : Type*} [Fintype ι]

theorem card_T3 : Fintype.card (T3 ι) = 3 * Fintype.card ι := by
  rw [Fintype.card_sum, Fintype.card_sum]
  ring

/-- The mass of the shell `n`, summed over the integral choices, after normalizing the factors. -/
def shellMass (H : ℕ) (c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ)
    (n : ℕ) : ℝ :=
  ∑ k ∈ cube ι H ×ˢ cube ι H, ∑ v : V2367Shell (Fintype.card (T3 ι) + 1) n,
    ‖c k v.1‖ * 125 ^ Fintype.card ι

theorem shellMass_nonneg (H : ℕ)
    (c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ) (n : ℕ) :
    0 ≤ shellMass H c n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by positivity)

theorem shellMass_le {g H q : ℕ}
    {c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ}
    (h : ∀ k n, ∑ v : V2367Shell (Fintype.card (T3 ι) + 1) n, ‖c k v.1‖ ≤
      shellK g (ampC (Fintype.card ι) H) (Fintype.card (T3 ι)) q / ((2 : ℝ) ^ n) ^ q) (n : ℕ) :
    shellMass H c n ≤ massC g q (Fintype.card ι) H / ((2 : ℝ) ^ n) ^ q := by
  unfold shellMass
  have h1 : ∀ k ∈ cube ι H ×ˢ cube ι H, ∑ v : V2367Shell (Fintype.card (T3 ι) + 1) n,
      ‖c k v.1‖ * 125 ^ Fintype.card ι ≤
        shellK g (ampC (Fintype.card ι) H) (3 * Fintype.card ι) q / ((2 : ℝ) ^ n) ^ q *
          125 ^ Fintype.card ι := by
    intro k _
    rw [← sum_mul]
    have h2 := h k n
    have e : shellK g (ampC (Fintype.card ι) H) (Fintype.card (T3 ι)) q =
        shellK g (ampC (Fintype.card ι) H) (3 * Fintype.card ι) q := by rw [card_T3]
    rw [e] at h2
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_const, card_product, cube_card, nsmul_eq_mul, Nat.cast_mul]
  unfold massC
  ring

end One

/-! ### Two atoms -/

/-- Combining two dyadic shell decompositions: the pairs of shells with maximum `N`. -/
theorem pair_shell {S S' : ℕ → ℝ} {M M' : ℝ} {q : ℕ} (hq : 1 ≤ q) (h0 : ∀ n, 0 ≤ S n)
    (h0' : ∀ n, 0 ≤ S' n) (hM : 0 ≤ M) (hM' : 0 ≤ M') (h : ∀ n, S n ≤ M / ((2 : ℝ) ^ n) ^ q)
    (h' : ∀ n, S' n ≤ M' / ((2 : ℝ) ^ n) ^ q) (N : ℕ) :
    ∑ p ∈ (range (N + 1) ×ˢ range (N + 1)).filter (fun p => max p.1 p.2 = N),
      S p.1 * S' p.2 ≤ 4 * (M * M') / ((2 : ℝ) ^ N) ^ q := by
  classical
  have hNmem : N ∈ range (N + 1) := mem_range.2 (Nat.lt_succ_self N)
  have hgeo : ∀ {T : ℕ → ℝ} {L : ℝ}, 0 ≤ L → (∀ n, T n ≤ L / ((2 : ℝ) ^ n) ^ q) →
      ∑ n ∈ range (N + 1), T n ≤ 2 * L := by
    intro T L hL hT
    have h1 : ∀ n ∈ range (N + 1), T n ≤ L * (1 / (2 : ℝ)) ^ n := by
      intro n _
      refine (hT n).trans ?_
      have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have h3 : (2 : ℝ) ^ n ≤ (2 ^ n) ^ q := by
        calc (2 : ℝ) ^ n = (2 ^ n) ^ 1 := (pow_one _).symm
          _ ≤ (2 ^ n) ^ q := pow_le_pow_right₀ h2 hq
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hL (by positivity) h3
    calc ∑ n ∈ range (N + 1), T n ≤ ∑ n ∈ range (N + 1), L * (1 / (2 : ℝ)) ^ n := sum_le_sum h1
      _ = L * ∑ n ∈ range (N + 1), (1 / (2 : ℝ)) ^ n := (mul_sum _ _ _).symm
      _ ≤ L * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hL
      _ = 2 * L := mul_comm _ _
  have hpt : ∀ p ∈ range (N + 1) ×ˢ range (N + 1),
      (if max p.1 p.2 = N then S p.1 * S' p.2 else 0) ≤
        (if p.2 = N then S p.1 * S' p.2 else 0) + (if p.1 = N then S p.1 * S' p.2 else 0) := by
    intro p _
    have hp : 0 ≤ S p.1 * S' p.2 := mul_nonneg (h0 _) (h0' _)
    by_cases h1 : max p.1 p.2 = N
    · rw [if_pos h1]
      rcases le_total p.1 p.2 with h2 | h2
      · rw [max_eq_right h2] at h1
        rw [if_pos h1]
        split_ifs <;> linarith
      · rw [max_eq_left h2] at h1
        rw [if_pos (c := p.1 = N) h1]
        split_ifs <;> linarith
    · rw [if_neg h1]
      split_ifs <;> linarith
  have e1 : ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
      (if p.2 = N then S p.1 * S' p.2 else 0) = (∑ n ∈ range (N + 1), S n) * S' N := by
    refine (sum_product _ _ _).trans ?_
    rw [sum_mul]
    refine sum_congr rfl fun n _ => ?_
    show ∑ n' ∈ range (N + 1), (if n' = N then S n * S' n' else 0) = _
    rw [sum_ite_eq' (range (N + 1)) N fun n' => S n * S' n', if_pos hNmem]
  have e2 : ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
      (if p.1 = N then S p.1 * S' p.2 else 0) = S N * ∑ n ∈ range (N + 1), S' n := by
    refine (sum_product _ _ _).trans ?_
    show ∑ n ∈ range (N + 1), ∑ n' ∈ range (N + 1), (if n = N then S n * S' n' else 0) = _
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun n' _ => ?_
    rw [sum_ite_eq' (range (N + 1)) N fun n => S n * S' n', if_pos hNmem]
  have hd : (0 : ℝ) < ((2 : ℝ) ^ N) ^ q := by positivity
  rw [sum_filter]
  calc _ ≤ ∑ p ∈ range (N + 1) ×ˢ range (N + 1),
        ((if p.2 = N then S p.1 * S' p.2 else 0) + (if p.1 = N then S p.1 * S' p.2 else 0)) :=
        sum_le_sum hpt
    _ = (∑ n ∈ range (N + 1), S n) * S' N + S N * ∑ n ∈ range (N + 1), S' n := by
        rw [sum_add_distrib, e1, e2]
    _ ≤ (2 * M) * (M' / ((2 : ℝ) ^ N) ^ q) + (M / ((2 : ℝ) ^ N) ^ q) * (2 * M') :=
        add_le_add (mul_le_mul (hgeo hM h) (h' N) (h0' N) (by positivity))
          (mul_le_mul (h N) (hgeo hM' h') (sum_nonneg fun n _ => h0' n) (by positivity))
    _ = _ := by
        field_simp
        ring

section Pair

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The combined factors at `y_a`, `y_b`, `t`: direct sums of horizontal coordinates. -/
def pairA (φ : Atom ι) (φ' : Atom κ) (i i' a b : ℤ) (ki : ι → ℤ) (ki' : κ → ℤ)
    (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ) (ν' : Fin (Fintype.card (T3 κ) + 1) → ℤ) :
    Atom (ι ⊕ κ) :=
  (atomA φ i a b ki fun j => ν (emb (inA j))).mul (atomA φ' i' a b ki' fun j => ν' (emb (inA j)))

def pairB (φ : Atom ι) (φ' : Atom κ) (i i' a b : ℤ) (k : (ι → ℤ) × (ι → ℤ))
    (k' : (κ → ℤ) × (κ → ℤ)) (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ)
    (ν' : Fin (Fintype.card (T3 κ) + 1) → ℤ) : Atom (ι ⊕ κ) :=
  (atomB φ i a b k.1 k.2 fun j => ν (emb (inB j))).mul
    (atomB φ' i' a b k'.1 k'.2 fun j => ν' (emb (inB j)))

def pairT (φ : Atom ι) (φ' : Atom κ) (i i' a b : ℤ)
    (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ) (ν' : Fin (Fintype.card (T3 κ) + 1) → ℤ) :
    Atom (ι ⊕ κ) :=
  (atomT φ i a b fun j => ν (emb (inT j))).mul (atomT φ' i' a b fun j => ν' (emb (inT j)))

/-- One term `ψ_a(y_a) ψ_b(y_b) Q(t)` of the expansion (4). -/
def pairTerm (φ : Atom ι) (φ' : Atom κ) (i i' a b : ℤ) (k : (ι → ℤ) × (ι → ℤ))
    (k' : (κ → ℤ) × (κ → ℤ)) (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ)
    (ν' : Fin (Fintype.card (T3 κ) + 1) → ℤ) (x t : ℝ) : ℂ :=
  (pairA φ φ' i i' a b k.1 k'.1 ν ν').eval (x + a * t) *
    ((pairB φ φ' i i' a b k k' ν ν').eval (x + b * t) *
      (pairT φ φ' i i' a b ν ν').eval t)

theorem pairTerm_eq (φ : Atom ι) (φ' : Atom κ) (i i' a b : ℤ) (k : (ι → ℤ) × (ι → ℤ))
    (k' : (κ → ℤ) × (κ → ℤ)) (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ)
    (ν' : Fin (Fintype.card (T3 κ) + 1) → ℤ) (x t : ℝ) :
    pairTerm φ φ' i i' a b k k' ν ν' x t =
      sepTerm φ i a b k ν x t * sepTerm φ' i' a b k' ν' x t := by
  have hA := eval_mul (atomA φ i a b k.1 fun j => ν (emb (inA j)))
    (atomA φ' i' a b k'.1 fun j => ν' (emb (inA j))) (wave_supp _) (wave_supp _) (x + a * t)
  have hB := eval_mul (atomB φ i a b k.1 k.2 fun j => ν (emb (inB j)))
    (atomB φ' i' a b k'.1 k'.2 fun j => ν' (emb (inB j))) (wave_supp _) (wave_supp _) (x + b * t)
  have hT := eval_mul (atomT φ i a b fun j => ν (emb (inT j)))
    (atomT φ' i' a b fun j => ν' (emb (inT j))) (wave_supp _) (wave_supp _) t
  unfold pairTerm pairA pairB pairT sepTerm
  rw [← hA, ← hB, ← hT]
  ring

/-- The one-atom series is absolutely summable. -/
theorem one_summable {H : ℕ} {φ : Atom ι}
    {c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ}
    (hc : ∀ k, Summable fun ν => ‖c k ν‖) (i a b : ℤ) (x t : ℝ) :
    Summable fun ν => ‖φ.c * ∑ k ∈ cube ι H ×ˢ cube ι H,
      c k ν * sepTerm φ i a b k ν x t‖ := by
  have hs : Summable fun ν => ‖φ.c‖ * ∑ k ∈ cube ι H ×ˢ cube ι H,
      ‖c k ν‖ * 125 ^ Fintype.card ι :=
    (summable_sum fun k _ => (hc k).mul_right _).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_) hs
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_))
    (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (sepTerm_norm φ i a b k ν x t) (norm_nonneg _)

end Pair

/-- **Lemma 4.5 (Progression separation).**  Let `φ, φ'` be atoms of complexity at most `H`, read
at `y_i = x + i t` and `y_{i'} = x + i' t`, and let `a ≠ b` be two further slots.  Then
`φ(y_i) φ'(y_{i'})` is the sum of an absolutely convergent series of terms
`c · ψ_a(y_a) ψ_b(y_b) Q(t)`.  With `D = qp C (log H)`, quasipolynomial in `H`:

* the terms whose two Fourier indices lie in shells with maximum `N`, that is `T = 2^N`, have
  normalized coefficient mass at most `D T^(-100)`;
* in such a shell the three factors are atoms of complexity at most `D T²`.

The constant `C` depends only on the Gevrey order `g`. -/
theorem lemma_4_5 {g : ℕ} (hg : 5 ≤ g) : ∃ C : ℕ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {H : ℕ}
    {φ : Atom ι} {φ' : Atom κ}, Cx g H φ → Cx g H φ' → ∀ {i i' a b : ℤ}, a ≠ b → |b - a| ≤ 3 →
    |i - a| ≤ 3 → |i - b| ≤ 3 → |i' - a| ≤ 3 → |i' - b| ≤ 3 →
    ∃ (c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ)
      (c' : (κ → ℤ) × (κ → ℤ) → (Fin (Fintype.card (T3 κ) + 1) → ℤ) → ℂ),
      -- the exact expansion
      (∀ x t : ℝ, HasSum (fun p : (Fin (Fintype.card (T3 ι) + 1) → ℤ) ×
            (Fin (Fintype.card (T3 κ) + 1) → ℤ) =>
          ∑ k ∈ cube ι H ×ˢ cube ι H, ∑ k' ∈ cube κ H ×ˢ cube κ H,
            (φ.c * φ'.c * (c k p.1 * c' k' p.2)) * pairTerm φ φ' i i' a b k k' p.1 p.2 x t)
        (φ.eval (x + i * t) * φ'.eval (x + i' * t))) ∧
      -- the coefficient mass in the shell `T = 2^N`
      (∀ N : ℕ, ∑ m ∈ (range (N + 1) ×ˢ range (N + 1)).filter (fun m => max m.1 m.2 = N),
          shellMass H c m.1 * shellMass H c' m.2 ≤
            qp C (Real.log H) / ((2 : ℝ) ^ N) ^ 100) ∧
      -- the complexity of the factors in that shell
      (∀ (N n n' : ℕ), n ≤ N → n' ≤ N → ∃ H' : ℕ, (H' : ℝ) ≤ qp C (Real.log H) * (2 ^ N) ^ 2 ∧
        ∀ (v : V2367Shell (Fintype.card (T3 ι) + 1) n)
          (v' : V2367Shell (Fintype.card (T3 κ) + 1) n') (k : (ι → ℤ) × (ι → ℤ))
          (k' : (κ → ℤ) × (κ → ℤ)),
          Cx g H' (pairA φ φ' i i' a b k.1 k'.1 v.1 v'.1) ∧
            Cx g H' (pairB φ φ' i i' a b k k' v.1 v'.1) ∧
              Cx g H' (pairT φ φ' i i' a b v.1 v'.1)) := by
  obtain ⟨C₁, h₁⟩ := mass_quasi g 100
  obtain ⟨C₂, h₂⟩ := facC_quasi
  refine ⟨(4 + (C₁ + C₁)) + (4 + (C₂ + C₂)), ?_⟩
  intro ι κ _ _ H φ φ' hφ hφ' i i' a b hab hba hia hib hia' hib'
  obtain ⟨c, m1, s1, e1⟩ := lemma_4_5_one hg hφ hab hba hia
  obtain ⟨c', m2, s2, e2⟩ := lemma_4_5_one hg hφ' hab hba hia'
  have hH := hφ.base
  have hx0 : 0 ≤ Real.log H := (Nat.cast_nonneg _).trans hφ.dim
  have n4 : (4 : ℝ) ≤ qp 4 (Real.log H) := by exact_mod_cast nat_le_qp 4 hx0
  refine ⟨c, c', fun x t => ?_, fun N => ?_, fun N n n' hn hn' => ?_⟩
  · have hprod := (e1 x t).mul (e2 x t) (summable_mul_of_summable_norm
      (one_summable s1 i a b x t) (one_summable s2 i' a b x t))
    refine hprod.congr_fun fun p => ?_
    show _ = (φ.c * ∑ k ∈ cube ι H ×ˢ cube ι H, c k p.1 * sepTerm φ i a b k p.1 x t) *
      (φ'.c * ∑ k' ∈ cube κ H ×ˢ cube κ H, c' k' p.2 * sepTerm φ' i' a b k' p.2 x t)
    rw [mul_mul_mul_comm, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k' _ => ?_
    rw [pairTerm_eq]
    ring
  · have b1 := massC_nonneg g 100 (Fintype.card ι) (by omega : 1 ≤ H)
    have b2 := massC_nonneg g 100 (Fintype.card κ) (by omega : 1 ≤ H)
    refine (pair_shell (by norm_num) (shellMass_nonneg H c) (shellMass_nonneg H c') b1 b2
      (shellMass_le fun k n => m1 k 100 n) (shellMass_le fun k n => m2 k 100 n) N).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_qp hx0 n4 (mul_nonneg b1 b2)
      (mul_le_qp hx0 (h₁ hH hφ.dim) b2 (h₁ hH hφ'.dim))).trans
        (qp_mono (Nat.le_add_right _ _) hx0)
  · refine ⟨4 * facC (Fintype.card ι) H n * facC (Fintype.card κ) H n', ?_, fun v v' k k' =>
      ⟨(atomA_cx hg hφ hab hba hib k.1 v).mul (by omega) (atomA_cx hg hφ' hab hba hib' k'.1 v'),
        (atomB_cx hg hφ hab hba hia k.1 k.2 v).mul (by omega)
          (atomB_cx hg hφ' hab hba hia' k'.1 k'.2 v'),
        (atomT_cx hg hφ hia hib v).mul (by omega) (atomT_cx hg hφ' hia' hib' v')⟩⟩
    set D := qp C₂ (Real.log H) with hD
    have hD0 : 0 ≤ D := (qp_pos _ _).le
    have f1 : (facC (Fintype.card ι) H n : ℝ) ≤ D * 2 ^ N :=
      (h₂ hH hφ.dim n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hn) hD0)
    have f2 : (facC (Fintype.card κ) H n' : ℝ) ≤ D * 2 ^ N :=
      (h₂ hH hφ'.dim n').trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hn') hD0)
    have f3 : (4 : ℝ) * (D * D) ≤ qp ((4 + (C₁ + C₁)) + (4 + (C₂ + C₂))) (Real.log H) :=
      (mul_le_qp hx0 n4 (mul_nonneg hD0 hD0) (qp_mul C₂ C₂ hx0)).trans
        (qp_mono (Nat.le_add_left _ _) hx0)
    calc ((4 * facC (Fintype.card ι) H n * facC (Fintype.card κ) H n' : ℕ) : ℝ)
        = 4 * ((facC (Fintype.card ι) H n : ℝ) * (facC (Fintype.card κ) H n' : ℝ)) := by
          push_cast
          ring
      _ ≤ 4 * ((D * 2 ^ N) * (D * 2 ^ N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul f1 f2 (Nat.cast_nonneg _) (by positivity))
            (by norm_num)
      _ = 4 * (D * D) * (2 ^ N) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right f3 (by positivity)

end Chart

end

end OpenAI086.Manuscript

#print axioms OpenAI086.Manuscript.Chart.lemma_4_5
