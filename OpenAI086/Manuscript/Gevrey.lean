import OpenAI086.Manuscript.Lemma42
import OpenAI086.Native.OuterSmoothCutoffs
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Gevrey bounds and the quantitative half of Lemma 4.2 (pp. 15–16)

`Gev g A f` says that `f` is smooth and `‖D^k f‖ ≤ (A (k+1))^(g (k+1))` for every `k`, which is the
derivative condition of Definition 4.1 for a fixed integer order `g`.  The norm is the operator
norm of the full derivative on `ℝ^ι` with the maximum norm; it dominates every partial derivative.

* closure: `Gev.conj`, `Gev.mul` (constant `4AB`), `Gev.prod`, `Gev.comp_affine`;
* examples: a linear phase (`ep_linear`), the older smooth step (`step_gev`), a partition of unity
  `rho` by integer translates (`rho_sum`), a wider bump `bump`;
* `Cx g H a`: the atom `a` has complexity at most `H` (Definition 4.1);
* **Lemma 4.2 with its complexity bounds**: `Cx.conj`, `Cx.scale`, `Cx.mul`, `Cx.translate`;
* `Cx.eval_bound`: the supremum bound `(2H+1)^d H^g` for an atom.
-/

namespace OpenAI086.Manuscript.Chart

open Finset
open scoped Real

noncomputable section

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Smooth with `‖D^k f‖ ≤ (A (k+1))^(g (k+1))`. -/
def Gev (g : ℕ) (A : ℝ) (f : E → ℂ) : Prop :=
  (∀ n : ℕ, ContDiff ℝ n f) ∧
    ∀ (k : ℕ) (x : E), ‖iteratedFDeriv ℝ k f x‖ ≤ (A * ((k : ℝ) + 1)) ^ (g * (k + 1))

theorem Gev.mono {g : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) {f : E → ℂ} (h : Gev g A f) :
    Gev g B f := by
  refine ⟨h.1, fun k x => (h.2 k x).trans ?_⟩
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  exact pow_le_pow_left₀ (mul_nonneg hA hk) (mul_le_mul_of_nonneg_right hAB hk) _

theorem Gev.order_mono {g g' : ℕ} (hg : g ≤ g') {A : ℝ} (hA : 1 ≤ A) {f : E → ℂ}
    (h : Gev g A f) : Gev g' A f := by
  refine ⟨h.1, fun k x => (h.2 k x).trans ?_⟩
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : 1 ≤ A * ((k : ℝ) + 1) := by nlinarith
  exact pow_le_pow_right₀ h1 (Nat.mul_le_mul_right _ hg)

/-- The supremum bound. -/
theorem Gev.bound {g : ℕ} {A : ℝ} {f : E → ℂ} (h : Gev g A f) (x : E) : ‖f x‖ ≤ A ^ g := by
  have h0 := h.2 0 x
  rw [norm_iteratedFDeriv_zero] at h0
  have e : (A * (((0 : ℕ) : ℝ) + 1)) ^ (g * (0 + 1)) = A ^ g := by
    rw [Nat.cast_zero, zero_add, zero_add, mul_one, mul_one]
  rwa [e] at h0

theorem Gev.conj {g : ℕ} {A : ℝ} {f : E → ℂ} (h : Gev g A f) :
    Gev g A fun x => (starRingEnd ℂ) (f x) := by
  refine ⟨fun n => Complex.conjLIE.contDiff.comp (h.1 n), fun k x => ?_⟩
  have e := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) Complex.conjLIE f x k
  exact (le_of_eq e).trans (h.2 k x)

theorem gev_one (g : ℕ) : Gev g 1 fun _ : E => (1 : ℂ) := by
  refine ⟨fun n => contDiff_const, fun k x => ?_⟩
  have hk : (1 : ℝ) ≤ 1 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : (1 : ℝ) ≤ (1 * ((k : ℝ) + 1)) ^ (g * (k + 1)) := one_le_pow₀ hk
  by_cases h : k = 0
  · subst h
    rw [norm_iteratedFDeriv_zero, norm_one]
    exact h1
  · rw [iteratedFDeriv_const_of_ne h]
    show ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ)‖ ≤ _
    rw [norm_zero]
    linarith

/-- **Closure under products**, from the Leibniz rule. -/
theorem Gev.mul {g : ℕ} (hg : 1 ≤ g) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) {f h : E → ℂ}
    (hf : Gev g A f) (hh : Gev g B h) : Gev g (4 * A * B) fun x => f x * h x := by
  refine ⟨fun n => (hf.1 n).mul (hh.1 n), fun n x => ?_⟩
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN0 : 0 ≤ N := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hAB : 1 ≤ A * B := by nlinarith
  have hterm : ∀ i ∈ range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (n - i) h x‖ ≤
        (n.choose i : ℝ) * ((A * B) ^ (g * (n + 1)) * N ^ (g * (n + 2))) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have b1 : ‖iteratedFDeriv ℝ i f x‖ ≤ (A * N) ^ (g * (i + 1)) := by
      refine (hf.2 i x).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (i : ℝ) ≤ n := by exact_mod_cast hin
      exact mul_le_mul_of_nonneg_left (by linarith) hA0
    have b2 : ‖iteratedFDeriv ℝ (n - i) h x‖ ≤ (B * N) ^ (g * (n - i + 1)) := by
      refine (hh.2 (n - i) x).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
      exact mul_le_mul_of_nonneg_left (by linarith) hB0
    have c1 : A ^ (g * (i + 1)) ≤ A ^ (g * (n + 1)) :=
      pow_le_pow_right₀ hA (Nat.mul_le_mul_left _ (by omega))
    have c2 : B ^ (g * (n - i + 1)) ≤ B ^ (g * (n + 1)) :=
      pow_le_pow_right₀ hB (Nat.mul_le_mul_left _ (by omega))
    have e : g * (i + 1) + g * (n - i + 1) = g * (n + 2) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) h x‖
        ≤ (A * N) ^ (g * (i + 1)) * (B * N) ^ (g * (n - i + 1)) :=
          mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
      _ = (A ^ (g * (i + 1)) * B ^ (g * (n - i + 1))) * N ^ (g * (n + 2)) := by
          rw [mul_pow, mul_pow, ← e, pow_add]
          ring
      _ ≤ (A ^ (g * (n + 1)) * B ^ (g * (n + 1))) * N ^ (g * (n + 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul c1 c2 (by positivity) (by positivity))
            (by positivity)
      _ = _ := by rw [mul_pow]
  have hsum : ∑ i ∈ range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have hN2 : N ≤ 2 ^ (n + 1) := by
    have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
    push_cast at h2
    exact h2
  calc ‖iteratedFDeriv ℝ n (fun y => f y * h y) x‖
      ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
          ‖iteratedFDeriv ℝ (n - i) h x‖ :=
        norm_iteratedFDeriv_mul_le (hf.1 n) (hh.1 n) x le_rfl
    _ ≤ ∑ i ∈ range (n + 1),
          (n.choose i : ℝ) * ((A * B) ^ (g * (n + 1)) * N ^ (g * (n + 2))) := sum_le_sum hterm
    _ = 2 ^ n * ((A * B) ^ (g * (n + 1)) * N ^ (g * (n + 2))) := by rw [← sum_mul, hsum]
    _ = (A * B) ^ (g * (n + 1)) * N ^ (g * (n + 1)) * (2 ^ n * N ^ g) := by
        rw [show g * (n + 2) = g * (n + 1) + g by ring, pow_add]
        ring
    _ ≤ (A * B) ^ (g * (n + 1)) * N ^ (g * (n + 1)) *
          (2 ^ (g * (n + 1)) * 2 ^ (g * (n + 1))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
          (by positivity)
        · refine pow_le_pow_right₀ (by norm_num) ?_
          calc n ≤ 1 * (n + 1) := by omega
            _ ≤ g * (n + 1) := Nat.mul_le_mul_right _ hg
        · calc N ^ g ≤ (2 ^ (n + 1)) ^ g := pow_le_pow_left₀ hN0 hN2 g
            _ = 2 ^ (g * (n + 1)) := by rw [← pow_mul, Nat.mul_comm]
    _ = (4 * A * B * N) ^ (g * (n + 1)) := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        congr 1
        ring

theorem le_exponent {g : ℕ} (hg : 1 ≤ g) (k : ℕ) : k ≤ g * (k + 1) := by
  calc k ≤ 1 * (k + 1) := by omega
    _ ≤ g * (k + 1) := Nat.mul_le_mul_right _ hg

/-- Finite products. -/
theorem Gev.prod {ι : Type*} {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 1 ≤ A) (s : Finset ι)
    {f : ι → E → ℂ} (hf : ∀ i ∈ s, Gev g A (f i)) :
    Gev g ((4 * A) ^ s.card) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero]
    have e : (fun x : E => ∏ i ∈ (∅ : Finset ι), f i x) = fun _ => (1 : ℂ) := by
      funext x
      exact prod_empty
    rw [e]
    exact gev_one g
  | insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih fun i hi => hf i (mem_insert_of_mem hi)
    have h3 := h1.mul hg hA (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 4 * A)) h2
    have e : (fun x : E => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x
      exact prod_insert ha
    rw [e, card_insert_of_notMem ha, pow_succ, mul_comm ((4 * A) ^ s.card)]
    exact h3

/-- **Closure under affine substitutions.** -/
theorem Gev.comp_affine {g : ℕ} (hg : 1 ≤ g) {A K : ℝ} (hA : 0 ≤ A) (hK : 1 ≤ K) {f : E → ℂ}
    (hf : Gev g A f) (L : F →L[ℝ] E) (hL : ‖L‖ ≤ K) (b : E) :
    Gev g (A * K) fun x => f (L x + b) := by
  set f' : E → ℂ := fun y => f (y + b) with hf'
  have hs : ∀ n : ℕ, ContDiff ℝ n f' := fun n => (hf.1 n).comp (contDiff_id.add contDiff_const)
  refine ⟨fun n => (hs n).comp L.contDiff, fun k x => ?_⟩
  have e : iteratedFDeriv ℝ k (fun x => f (L x + b)) x =
      (iteratedFDeriv ℝ k f' (L x)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right (hs k) x (i := k) le_rfl
  have e2 : iteratedFDeriv ℝ k f' (L x) = iteratedFDeriv ℝ k f (L x + b) :=
    iteratedFDeriv_comp_add_right k b (L x)
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [e2, prod_const, card_univ, Fintype.card_fin]
  have hK0 : 0 ≤ K := by linarith
  have h1 : ‖L‖ ^ k ≤ K ^ (g * (k + 1)) :=
    (pow_le_pow_left₀ (norm_nonneg _) hL k).trans
      (pow_le_pow_right₀ hK (le_exponent hg k))
  calc ‖iteratedFDeriv ℝ k f (L x + b)‖ * ‖L‖ ^ k
      ≤ (A * ((k : ℝ) + 1)) ^ (g * (k + 1)) * K ^ (g * (k + 1)) :=
        mul_le_mul (hf.2 k _) h1 (by positivity) (by positivity)
    _ = _ := by
        rw [← mul_pow]
        congr 1
        ring

/-! ### Phases -/

theorem ep_contDiff (n : ℕ) : ContDiff ℝ n ep := by
  have h1 : ContDiff ℝ n fun t : ℝ => ((2 * π * t : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact (h1.mul contDiff_const).cexp

theorem ep_hasDerivAt (t : ℝ) : HasDerivAt ep (((2 * π : ℝ) : ℂ) * Complex.I * ep t) t := by
  have h0 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
    have h := (hasDerivAt_id t).const_mul (2 * π)
    rw [mul_one] at h
    exact h
  have h1 := (h0.ofReal_comp.mul_const Complex.I).cexp
  have e : ((2 * π : ℝ) : ℂ) * Complex.I * ep t =
      Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * (((2 * π : ℝ) : ℂ) * Complex.I) := by
    unfold ep
    ring
  rw [e]
  exact h1

theorem ep_iteratedDeriv (k : ℕ) :
    iteratedDeriv k ep = fun t => (((2 * π : ℝ) : ℂ) * Complex.I) ^ k * ep t := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    funext t
    rw [pow_zero, one_mul]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [((ep_hasDerivAt t).const_mul _).deriv, pow_succ]
    ring

theorem ep_gev {g : ℕ} (hg : 1 ≤ g) : Gev g 7 ep := by
  refine ⟨ep_contDiff, fun k t => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ep_iteratedDeriv]
  show ‖(((2 * π : ℝ) : ℂ) * Complex.I) ^ k * ep t‖ ≤ _
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  rw [norm_mul, ep_norm, mul_one, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hπ]
  have h7 : 2 * π ≤ 7 := by linarith [Real.pi_lt_d2]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc (2 * π) ^ k ≤ (7 * ((k : ℝ) + 1)) ^ k :=
        pow_le_pow_left₀ hπ (h7.trans (by linarith)) k
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (le_exponent hg k)

/-- A linear phase of slope at most `K`. -/
theorem ep_linear {g : ℕ} (hg : 1 ≤ g) (ℓ : E →L[ℝ] ℝ) {K : ℝ} (hK : 1 ≤ K) (hℓ : ‖ℓ‖ ≤ K)
    (c : ℝ) : Gev g (7 * K) fun x => ep (ℓ x + c) :=
  (ep_gev hg).comp_affine hg (by norm_num) hK ℓ hℓ c

end General

/-! ### One-variable cutoffs from the older smooth step -/

/-- The smooth step: `0` for `x ≤ 0`, `1` for `x ≥ 1`. -/
def st (x : ℝ) : ℂ := ((Native.v97Step x : ℝ) : ℂ)

theorem st_zero {x : ℝ} (hx : x ≤ 0) : st x = 0 := by
  have h : Native.v97Step x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold st
  rw [h, Complex.ofReal_zero]

theorem st_one {x : ℝ} (hx : 1 ≤ x) : st x = 1 := by
  have h : Native.v97Step x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  unfold st
  rw [h, Complex.ofReal_one]

theorem transition_symm (x : ℝ) : Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  unfold Real.smoothTransition
  have h := Real.smoothTransition.pos_denom x
  have e : 1 - (1 - x) = x := by ring
  rw [e, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, div_self h.ne']

theorem st_symm (x : ℝ) : st x + st (1 - x) = 1 := by
  have h : Native.v97Step x + Native.v97Step (1 - x) = 1 := by
    have h1 := transition_symm (3 * x - 1)
    have e : 1 - (3 * x - 1) = 3 * (1 - x) - 1 := by ring
    rw [e] at h1
    exact h1
  unfold st
  rw [← Complex.ofReal_add, h, Complex.ofReal_one]

/-- The step is Gevrey of order five. -/
theorem step_gev {g : ℕ} (hg : 5 ≤ g) : Gev g 3000 st := by
  have h5 : Gev 5 3000 st := by
    refine ⟨fun n => Complex.ofRealCLM.contDiff.comp (Native.v97_step_smooth n), fun k x => ?_⟩
    have e : ‖iteratedFDeriv ℝ k st x‖ = |Native.v97StepJet k x| := by
      have e1 : ‖iteratedFDeriv ℝ k st x‖ = ‖iteratedFDeriv ℝ k Native.v97Step x‖ :=
        Complex.ofRealLI.norm_iteratedFDeriv_comp_left
          (Native.v97_step_smooth k).contDiffAt (i := k) le_rfl
      rw [e1, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    rw [e]
    refine (Native.v106_step_horizon k k le_rfl x).trans ?_
    set N : ℝ := (k : ℝ) + 1 with hN
    have hN1 : 1 ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have he : Real.exp 2 ≤ 9 := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h2]
      calc Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 2
        _ = 9 := by norm_num
    have hR : 6 * Native.v106RecipBase k ≤ 3000 * N ^ 5 := by
      have e2 : 6 * Native.v106RecipBase k = 192 * N ^ 5 * Real.exp 2 := by
        unfold Native.v106RecipBase Native.v106BumpBase
        rw [← hN, show 2 * (k : ℝ) + 2 = 2 * N by rw [hN]; ring]
        ring
      rw [e2]
      have hp : 0 ≤ N ^ 5 := by positivity
      have h1 := mul_le_mul_of_nonneg_left he hp
      linarith
    have hR0 : 0 ≤ 6 * Native.v106RecipBase k := by
      have := Native.v106_recip_base_ge k
      have := Native.v106_bump_base_ge k
      linarith
    have hN5 : N ≤ N ^ 5 := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
    calc Real.exp 2 * N * (6 * Native.v106RecipBase k) ^ k
        ≤ (3000 * N ^ 5) * (3000 * N ^ 5) ^ k := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ hR0 hR k) (pow_nonneg hR0 k) (by positivity)
          have h1 := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ N)
          linarith
      _ = (3000 * N ^ 5) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ ((3000 * N) ^ 5) ^ (k + 1) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (3000 * N) ^ (5 * (k + 1)) := by rw [← pow_mul]
  exact h5.order_mono hg (by norm_num)

/-- `ρ₀(x) = s(1+x) s(1-x)`: support in `[-1,1]`, integer translates summing to one. -/
def rho0 (x : ℝ) : ℂ := st (1 + x) * st (1 - x)

/-- `b₀(x) = s(2+x) s(2-x)`: one on `[-1,1]`, support in `[-2,2]`. -/
def bump0 (x : ℝ) : ℂ := st (2 + x) * st (2 - x)

theorem st_shift {g : ℕ} (hg : 5 ≤ g) (c : ℝ) : Gev g 3000 fun x => st (c + x) := by
  have h := (step_gev hg).comp_affine (by omega) (by norm_num) le_rfl
    (ContinuousLinearMap.id ℝ ℝ) ContinuousLinearMap.norm_id_le c
  rw [mul_one] at h
  have e : (fun x => st (ContinuousLinearMap.id ℝ ℝ x + c)) = fun x => st (c + x) := by
    funext x
    show st (x + c) = _
    rw [add_comm]
  rwa [e] at h

theorem st_reflect {g : ℕ} (hg : 5 ≤ g) (c : ℝ) : Gev g 3000 fun x => st (c - x) := by
  have hn : ‖-ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
    rw [norm_neg]
    exact ContinuousLinearMap.norm_id_le
  have h := (step_gev hg).comp_affine (by omega) (by norm_num) le_rfl
    (-ContinuousLinearMap.id ℝ ℝ) hn c
  rw [mul_one] at h
  have e : (fun x => st ((-ContinuousLinearMap.id ℝ ℝ) x + c)) = fun x => st (c - x) := by
    funext x
    show st (-x + c) = _
    congr 1
    ring
  rwa [e] at h

theorem rho0_gev {g : ℕ} (hg : 5 ≤ g) : Gev g 36000000 rho0 := by
  have h := (st_shift hg 1).mul (by omega) (by norm_num) (by norm_num) (st_reflect hg 1)
  have e : (4 * 3000 * 3000 : ℝ) = 36000000 := by norm_num
  rw [e] at h
  exact h

theorem bump0_gev {g : ℕ} (hg : 5 ≤ g) : Gev g 36000000 bump0 := by
  have h := (st_shift hg 2).mul (by omega) (by norm_num) (by norm_num) (st_reflect hg 2)
  have e : (4 * 3000 * 3000 : ℝ) = 36000000 := by norm_num
  rw [e] at h
  exact h

theorem rho0_support {x : ℝ} (hx : rho0 x ≠ 0) : |x| < 1 := by
  refine abs_lt.2 ⟨?_, ?_⟩
  · by_contra h
    exact hx (by unfold rho0; rw [st_zero (by linarith [not_lt.1 h]), zero_mul])
  · by_contra h
    exact hx (by unfold rho0; rw [st_zero (x := 1 - x) (by linarith [not_lt.1 h]), mul_zero])

theorem rho0_zero : rho0 0 = 1 := by
  unfold rho0
  rw [st_one (by norm_num), st_one (by norm_num), mul_one]

theorem rho0_int {z : ℤ} (hz : z ≠ 0) : rho0 (z : ℝ) = 0 := by
  by_contra h
  have h1 := rho0_support h
  have h2 : |z| < 1 := by exact_mod_cast h1
  exact hz (Int.abs_lt_one_iff.1 h2)

theorem bump0_support {x : ℝ} (hx : bump0 x ≠ 0) : |x| ≤ 2 := by
  refine abs_le.2 ⟨?_, ?_⟩
  · by_contra h
    exact hx (by unfold bump0; rw [st_zero (by linarith [not_le.1 h]), zero_mul])
  · by_contra h
    exact hx (by unfold bump0; rw [st_zero (x := 2 - x) (by linarith [not_le.1 h]), mul_zero])

theorem bump0_one {x : ℝ} (hx : |x| ≤ 1) : bump0 x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  unfold bump0
  rw [st_one (by linarith), st_one (by linarith), mul_one]

/-- The integer translates of `ρ₀` sum to one; any finite set containing the active ones works. -/
theorem rho0_sum (x : ℝ) (s : Finset ℤ) (hs : ∀ n : ℤ, rho0 (x - n) ≠ 0 → n ∈ s) :
    ∑ n ∈ s, rho0 (x - n) = 1 := by
  classical
  have hf1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hf2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hne : ⌊x⌋ ≠ ⌊x⌋ + 1 := by omega
  have hout : ∀ n : ℤ, n ∉ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ) → rho0 (x - n) = 0 := by
    intro n hn
    by_contra h
    obtain ⟨h1, h2⟩ := abs_lt.1 (rho0_support h)
    apply hn
    have a1 : (n : ℝ) < (⌊x⌋ : ℝ) + 2 := by linarith
    have a2 : (⌊x⌋ : ℝ) - 1 < n := by linarith
    have a3 : n < ⌊x⌋ + 2 := by exact_mod_cast a1
    have a4 : ⌊x⌋ - 1 < n := by exact_mod_cast a2
    rw [mem_insert, mem_singleton]
    omega
  have e1 : ∑ n ∈ s, rho0 (x - n) = ∑ n ∈ s ∪ {⌊x⌋, ⌊x⌋ + 1}, rho0 (x - n) :=
    sum_subset subset_union_left fun n _ hn => by
      by_contra h
      exact hn (hs n h)
  have e2 : ∑ n ∈ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ), rho0 (x - n) =
      ∑ n ∈ s ∪ {⌊x⌋, ⌊x⌋ + 1}, rho0 (x - n) :=
    sum_subset subset_union_right fun n _ hn => hout n hn
  rw [e1, ← e2, sum_pair hne]
  set r : ℝ := x - ⌊x⌋ with hr
  have hc : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = r - 1 := by
    rw [hr]
    push_cast
    ring
  rw [hc]
  have r0 : 0 ≤ r := by rw [hr]; linarith
  have r1 : r < 1 := by rw [hr]; linarith
  unfold rho0
  rw [st_one (x := 1 + r) (by linarith), st_one (x := 1 - (r - 1)) (by linarith), one_mul, mul_one,
    show 1 + (r - 1) = r by ring, add_comm]
  exact st_symm r

/-! ### Products over the horizontal coordinates -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `ρ(u) = ∏ ρ₀(uᵢ)`. -/
def rho (u : ι → ℝ) : ℂ := ∏ i, rho0 (u i)

/-- `B(u) = ∏ b₀(uᵢ)`. -/
def bump (u : ι → ℝ) : ℂ := ∏ i, bump0 (u i)

/-- The Gevrey constant of `ρ` and `B` in dimension `d`. -/
def cutC (d : ℕ) : ℝ := (4 * 36000000) ^ d

theorem one_le_cutC (d : ℕ) : 1 ≤ cutC d := one_le_pow₀ (by norm_num)

theorem proj_norm (i : ι) :
    ‖(ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact norm_le_pi_norm x i

theorem coord_gev {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 0 ≤ A) {f : ℝ → ℂ} (hf : Gev g A f) (i : ι) :
    Gev g A fun u : ι → ℝ => f (u i) := by
  have h := hf.comp_affine hg hA le_rfl (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
    (proj_norm i) 0
  rw [mul_one] at h
  have e : (fun u : ι → ℝ => f ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) u + 0)) =
      fun u => f (u i) := by
    funext u
    show f (u i + 0) = _
    rw [add_zero]
  rwa [e] at h

theorem rho_gev {g : ℕ} (hg : 5 ≤ g) :
    Gev g (cutC (Fintype.card ι)) (rho : (ι → ℝ) → ℂ) := by
  have h := Gev.prod (E := ι → ℝ) (g := g) (by omega) (by norm_num) (univ : Finset ι)
    (f := fun i u => rho0 (u i))
    fun i _ => coord_gev (by omega) (by norm_num) (rho0_gev hg) i
  rw [card_univ] at h
  exact h

theorem bump_gev {g : ℕ} (hg : 5 ≤ g) :
    Gev g (cutC (Fintype.card ι)) (bump : (ι → ℝ) → ℂ) := by
  have h := Gev.prod (E := ι → ℝ) (g := g) (by omega) (by norm_num) (univ : Finset ι)
    (f := fun i u => bump0 (u i))
    fun i _ => coord_gev (by omega) (by norm_num) (bump0_gev hg) i
  rw [card_univ] at h
  exact h

theorem rho_support {u : ι → ℝ} (hu : rho u ≠ 0) (i : ι) : |u i| < 1 :=
  rho0_support (prod_ne_zero_iff.1 hu i (mem_univ i))

theorem bump_support {u : ι → ℝ} (hu : bump u ≠ 0) (i : ι) : |u i| ≤ 2 :=
  bump0_support (prod_ne_zero_iff.1 hu i (mem_univ i))

theorem bump_one {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) : bump u = 1 :=
  prod_eq_one fun i _ => bump0_one (hu i)

theorem rho_zero : rho (0 : ι → ℝ) = 1 := prod_eq_one fun _ _ => rho0_zero

/-- **The equality cutoff**: `ρ` vanishes at every nonzero integer vector. -/
theorem rho_lat {n : ι → ℤ} (hn : n ≠ 0) : rho (lat n) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have hi' : n i ≠ 0 := hi
  exact prod_eq_zero (mem_univ i) (rho0_int hi')

/-- **The partition of unity** by lattice translates of `ρ`. -/
theorem rho_sum (u : ι → ℝ) {R : ℝ} (hR : 1 ≤ R) : ∑ n ∈ box u R, rho (u - lat n) = 1 := by
  have h := prod_univ_sum (fun i => Icc ⌈u i - R⌉ ⌊u i + R⌋) fun i n => rho0 (u i - (n : ℝ))
  have h1 : ∏ i, ∑ n ∈ Icc ⌈u i - R⌉ ⌊u i + R⌋, rho0 (u i - (n : ℝ)) = 1 := by
    refine prod_eq_one fun i _ => rho0_sum (u i) _ fun n hn => ?_
    obtain ⟨h1, h2⟩ := abs_lt.1 (rho0_support hn)
    exact mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  rw [h1] at h
  exact h.symm

/-! ### Complexity of an atom, and Lemma 4.2 -/

/-- Definition 4.1: complexity at most `H`, with Gevrey order `g`; the overall constant is
unimodular. -/
structure Cx (g H : ℕ) (a : Atom ι) : Prop where
  base : 2 ≤ H
  dim : (Fintype.card ι : ℝ) ≤ Real.log H
  height : ∀ i j, Cramer.BH H (a.C i j)
  supp : Supp a.χ H
  gev : Gev g H a.χ
  unit : ‖a.c‖ = 1

theorem bh_zero {H : ℕ} (hH : 1 ≤ H) : Cramer.BH H 0 :=
  ⟨0, 1, one_pos, hH, by rw [abs_zero]; exact Int.natCast_nonneg H, by norm_num⟩

theorem bh_neg {H : ℕ} {x : ℚ} (h : Cramer.BH H x) : Cramer.BH H (-x) := by
  obtain ⟨p, q, hq, hqH, hp, rfl⟩ := h
  refine ⟨-p, q, hq, hqH, by rwa [abs_neg], ?_⟩
  rw [Int.cast_neg, neg_div]

theorem bh_mul {H K : ℕ} {x y : ℚ} (hx : Cramer.BH H x) (hy : Cramer.BH K y) :
    Cramer.BH (H * K) (x * y) := by
  obtain ⟨p, q, hq, hqH, hp, rfl⟩ := hx
  obtain ⟨p', q', hq', hqK, hp', rfl⟩ := hy
  refine ⟨p * p', q * q', Nat.mul_pos hq hq', Nat.mul_le_mul hqH hqK, ?_, ?_⟩
  · rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul hp hp' (abs_nonneg _) (Int.natCast_nonneg H)
  · rw [Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

/-- A rational number of height at most `H` has absolute value at most `H`. -/
theorem bh_abs {H : ℕ} {x : ℚ} (h : Cramer.BH H x) : |(x : ℝ)| ≤ H := by
  obtain ⟨p, q, hq, _, hp, rfl⟩ := h
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hp1 : |(p : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hp
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div,
    abs_of_pos (by linarith : (0 : ℝ) < q)]
  exact (div_le_self (abs_nonneg _) hq1).trans hp1

theorem Cx.mono {g H H' : ℕ} (hH : H ≤ H') {a : Atom ι} (h : Cx g H a) : Cx g H' a := by
  have h2 := h.base
  have hc : (H : ℝ) ≤ H' := by exact_mod_cast hH
  have h0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  exact ⟨h2.trans hH, h.dim.trans (Real.log_le_log h0 hc), fun i j => (h.height i j).mono hH,
    fun x hx i => (h.supp x hx i).trans hc, h.gev.mono h0.le hc, h.unit⟩

/-- **Lemma 4.2, conjugation, with bounds.** -/
theorem Cx.conj {g H : ℕ} {a : Atom ι} (h : Cx g H a) : Cx g H a.conj where
  base := h.base
  dim := h.dim
  height i j := bh_neg (h.height i j)
  supp x hx := h.supp x fun h0 => hx (by
    show (starRingEnd ℂ) (a.χ x) = 0
    rw [h0, map_zero])
  gev := h.gev.conj
  unit := by
    show ‖(starRingEnd ℂ) a.c‖ = 1
    rw [Complex.norm_conj]
    exact h.unit

/-- **Lemma 4.2, rescaling**: the complexity does not change. -/
theorem Cx.scale {g H : ℕ} {a : Atom ι} (h : Cx g H a) (s : ℝ) : Cx g H (a.scale s) :=
  ⟨h.base, h.dim, h.height, h.supp, h.gev, h.unit⟩

/-- Restriction to some of the coordinates. -/
def resL (φ : κ → ι) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (φ j)

theorem resL_norm (φ : κ → ι) : ‖resL φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j => norm_le_pi_norm x (φ j)

theorem pull_gev {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 0 ≤ A) {f : (κ → ℝ) → ℂ} (hf : Gev g A f)
    (φ : κ → ι) : Gev g A fun x : ι → ℝ => f fun j => x (φ j) := by
  have h := hf.comp_affine hg hA le_rfl (resL φ) (resL_norm φ) 0
  rw [mul_one] at h
  have e : (fun x : ι → ℝ => f (resL φ x + 0)) = fun x => f fun j => x (φ j) := by
    funext x
    rw [add_zero]
    rfl
  rwa [e] at h

/-- **Lemma 4.2, products, with bounds**: complexity at most `4 H K`. -/
theorem Cx.mul {g H K : ℕ} (hg : 1 ≤ g) {a : Atom ι} {b : Atom κ} (ha : Cx g H a)
    (hb : Cx g K b) : Cx g (4 * H * K) (a.mul b) := by
  have h1 := ha.base
  have h2 := hb.base
  have hHK : H ≤ 4 * H * K := by nlinarith
  have hKH : K ≤ 4 * H * K := by nlinarith
  have r1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have r2 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  refine ⟨h1.trans hHK, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have hl : Real.log (((4 : ℕ) : ℝ) * H * K) = Real.log 4 + Real.log H + Real.log K := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      norm_num
    rw [hl]
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith [ha.dim, hb.dim]
  · intro i j
    have hz : Cramer.BH (4 * H * K) 0 := bh_zero (by omega)
    rcases i with i | i <;> rcases j with j | j
    · exact (ha.height i j).mono hHK
    · exact hz
    · exact hz
    · exact (hb.height i j).mono hKH
  · intro x hx i
    refine (mul_support a b ha.supp hb.supp x hx i).trans (max_le ?_ ?_)
    · exact_mod_cast hHK
    · exact_mod_cast hKH
  · have h := (pull_gev hg (by linarith) ha.gev (Sum.inl : ι → ι ⊕ κ)).mul hg r1 r2
      (pull_gev hg (by linarith) hb.gev (Sum.inr : κ → ι ⊕ κ))
    have e : ((4 * H * K : ℕ) : ℝ) = 4 * (H : ℝ) * K := by push_cast; ring
    rw [e]
    exact h
  · show ‖a.c * b.c‖ = 1
    rw [norm_mul, ha.unit, hb.unit, mul_one]

/-- The linear functional `w ↦ x·(C w)`. -/
def qfL (C : Matrix ι ι ℚ) (x : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, (x i * (C i j : ℝ)) • ContinuousLinearMap.proj j

theorem qfL_apply (C : Matrix ι ι ℚ) (x w : ι → ℝ) : qfL C x w = qf C x w := by
  unfold qfL qf
  rw [ContinuousLinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  show x i * (C i j : ℝ) * w j = _
  ring

theorem qfL_norm {C : Matrix ι ι ℚ} {H : ℕ} (hC : ∀ i j, Cramer.BH H (C i j)) {x : ι → ℝ} {P : ℝ}
    (hP : 0 ≤ P) (hx : ∀ i, |x i| ≤ P) :
    ‖qfL C x‖ ≤ (Fintype.card ι : ℝ) ^ 2 * P * H := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [qfL_apply, Real.norm_eq_abs]
  unfold qf
  have ht : ∀ i j, |x i * ((C i j : ℝ) * w j)| ≤ P * H * ‖w‖ := by
    intro i j
    rw [abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul (hx i) (mul_le_mul (bh_abs (hC i j)) ?_ (abs_nonneg _) (Nat.cast_nonneg _))
      (by positivity) hP
    exact norm_le_pi_norm w j
  calc |∑ i, ∑ j, x i * ((C i j : ℝ) * w j)|
      ≤ ∑ i, |∑ j, x i * ((C i j : ℝ) * w j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |x i * ((C i j : ℝ) * w j)| := sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ∑ _j : ι, P * H * ‖w‖ := sum_le_sum fun i _ => sum_le_sum fun j _ => ht i j
    _ = _ := by
        rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
        ring

/-- The complexity of a translate. -/
def transH (d P H : ℕ) : ℕ := 28 * H * (1 + d ^ 2 * P * H) + P

/-- **Lemma 4.2, translation, with bounds.** -/
theorem Cx.translate {g H P : ℕ} (hg : 1 ≤ g) {a : Atom ι} (ha : Cx g H a) (hP : 0 < P) (h : ℝ) :
    Cx g (transH (Fintype.card ι) P H) (a.translate h P) := by
  set d := Fintype.card ι with hd
  have h1 := ha.base
  have hHT : 28 * H * (1 + d ^ 2 * P * H) + P = transH d P H := rfl
  have hge : H + P ≤ transH d P H := by
    rw [← hHT]
    have : H * 1 ≤ 28 * H * (1 + d ^ 2 * P * H) :=
      Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
    omega
  have hH : H ≤ transH d P H := by omega
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hPr : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hm := ha.mono hH
  refine ⟨hm.base, hm.dim, hm.height, ?_, ?_, ?_⟩
  · intro x hx i
    refine (translate_support hP ha.supp x hx i).trans ?_
    exact_mod_cast hge
  · set A0 := a0 a h P with hA0
    set K : ℝ := 1 + (d : ℝ) ^ 2 * P * H with hK
    have hK1 : 1 ≤ K := by
      have : 0 ≤ (d : ℝ) ^ 2 * P * H := by positivity
      linarith
    have hA0b : ∀ i, |A0 i| ≤ P := fun i => by
      obtain ⟨b1, b2⟩ := a0_bounds a h P hP i
      rw [abs_of_nonneg b1]
      exact b2.le
    have hn : ‖qfL a.C A0‖ ≤ K := by
      have := qfL_norm ha.height hPr hA0b
      rw [hK]
      linarith
    have g1 : Gev g H fun w => a.χ (w + A0) := by
      have h := ha.gev.comp_affine hg (by linarith) le_rfl (ContinuousLinearMap.id ℝ (ι → ℝ))
        ContinuousLinearMap.norm_id_le A0
      rw [mul_one] at h
      exact h
    have g2 := ep_linear hg (qfL a.C A0) hK1 hn (qf a.C A0 A0)
    have g3 := g1.mul hg hHr (by linarith) g2
    have e : (a.translate h P).χ =
        fun w => a.χ (w + A0) * ep (qfL a.C A0 w + qf a.C A0 A0) := by
      funext w
      show a.χ (w + A0) * ep (qf a.C A0 (w + A0)) = _
      rw [qfL_apply, qf_add_right]
    rw [e]
    refine g3.mono (by positivity) ?_
    rw [← hHT, hK]
    push_cast
    linarith
  · show ‖a.c * ep _‖ = 1
    rw [norm_mul, ep_norm, ha.unit, mul_one]

/-- **Lemma 4.2, translation**: the translate by any real `h` is again an atom with the same
`λ, θ, C`, of complexity `transH d (H^(d²)) H`, independent of `h`. -/
theorem translate_exists {g H : ℕ} (hg : 1 ≤ g) {a : Atom ι} (ha : Cx g H a) (h : ℝ) :
    ∃ b : Atom ι, b.lam = a.lam ∧ b.θ = a.θ ∧ b.C = a.C ∧ (∀ y, a.eval (y + h) = b.eval y) ∧
      Cx g (transH (Fintype.card ι) (H ^ Fintype.card (ι × ι)) H) b := by
  obtain ⟨P, hP, hPH, hPC⟩ := exists_period ha.height
  refine ⟨a.translate h P, rfl, rfl, rfl, fun y => eval_translate hP hPC y,
    (ha.translate hg hP h).mono ?_⟩
  unfold transH
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPH)) _)) hPH

/-! ### The supremum bound -/

/-- At most `(2R+1)^d` lattice points are within distance `R` of a point. -/
theorem box_card (u : ι → ℝ) (R : ℕ) : (box u R).card ≤ (2 * R + 1) ^ Fintype.card ι := by
  unfold box
  rw [Fintype.card_piFinset]
  refine (prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => ?_).trans_eq (by rw [prod_const, card_univ])
  show (Icc ⌈u i - R⌉ ⌊u i + R⌋).card ≤ 2 * R + 1
  have h1 : (⌊u i + R⌋ : ℝ) ≤ u i + R := Int.floor_le _
  have h2 : u i - R ≤ (⌈u i - R⌉ : ℝ) := Int.le_ceil _
  have h3 : (⌊u i + R⌋ : ℝ) ≤ (⌈u i - R⌉ : ℝ) + 2 * (R : ℝ) := by linarith
  have h4 : ⌊u i + R⌋ ≤ ⌈u i - R⌉ + 2 * (R : ℤ) := by exact_mod_cast h3
  rw [Int.card_Icc]
  omega

theorem term_norm (χ : (ι → ℝ) → ℂ) (C : Matrix ι ι ℚ) (u : ι → ℝ) (n : ι → ℤ) :
    ‖termU χ C u n‖ = ‖χ (u - lat n)‖ := by
  unfold termU
  rw [norm_mul, ep_norm, mul_one]

/-- **An atom is bounded** by the number of active lattice points times the amplitude bound. -/
theorem eval_bound (a : Atom ι) {R : ℕ} (hs : Supp a.χ R) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, ‖a.χ x‖ ≤ M) (y : ℝ) :
    ‖a.eval y‖ ≤ ‖a.c‖ * ((2 * (R : ℝ) + 1) ^ Fintype.card ι * M) := by
  unfold Atom.eval
  rw [norm_mul, norm_mul, ep_norm, mul_one, tsum_term hs]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖∑ n ∈ box (a.hv y) R, termU a.χ a.C (a.hv y) n‖
      ≤ ∑ n ∈ box (a.hv y) R, ‖termU a.χ a.C (a.hv y) n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ box (a.hv y) R, M := sum_le_sum fun n _ => by
        rw [term_norm]
        exact hb _
    _ = ((box (a.hv y) R).card : ℝ) * M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        exact_mod_cast box_card (a.hv y) R

theorem Cx.eval_bound {g H : ℕ} {a : Atom ι} (h : Cx g H a) (y : ℝ) :
    ‖a.eval y‖ ≤ (2 * (H : ℝ) + 1) ^ Fintype.card ι * (H : ℝ) ^ g := by
  have h1 := Chart.eval_bound a h.supp (by positivity) h.gev.bound y
  rwa [h.unit, one_mul] at h1

end

end OpenAI086.Manuscript.Chart

#print axioms OpenAI086.Manuscript.Chart.translate_exists
#print axioms OpenAI086.Manuscript.Chart.Cx.mul
