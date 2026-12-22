import OpenAI086.Compat
import OpenAI086.Native.OuterPartition
import OpenAI086.Native.OuterRescaledCancellation
import OpenAI086.Native.OuterScaleLimit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Bounds

/-! V97, Lemma 2.4, p. 5: concrete smooth cutoff functions and their
actual derivative jets. The all-order quantitative Gevrey bound is NOT
proved here. Smoothness alone is not the admissibility derivative bound. -/
noncomputable section
namespace OpenAI086.Native
open Filter Set Topology MeasureTheory
open scoped BigOperators

/-- Transition region strictly inside (0,1), so endpoints lie in open
constant neighborhoods, including for every derivative. -/
def v97Step (x : ℝ) : ℝ := Real.smoothTransition (3*x-1)

/-- Odd cutoff equal to x³ near zero, vanishing outside [-2,2]. -/
def v97Phi (x : ℝ) : ℝ := x^3 * Real.smoothTransition (4-x^2)

abbrev v97StepJet (n : ℕ) := iteratedDeriv n v97Step
abbrev v97PhiJet (n : ℕ) := iteratedDeriv n v97Phi

theorem v97_step_smooth : ∀ n : ℕ, ContDiff ℝ n v97Step := by
  intro n
  unfold v97Step
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem v97_phi_smooth : ∀ n : ℕ, ContDiff ℝ n v97Phi := by
  intro n
  unfold v97Phi
  exact (by fun_prop : ContDiff ℝ n (fun x : ℝ => x^3)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem v97_smooth_jet_derivative (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (ContDiff.differentiable_iteratedDeriv n (hf (n+1))
    (by exact_mod_cast Nat.lt_succ_self n) x).hasDerivAt

theorem v97_step_left (n : ℕ) (x : ℝ) (hx : x ≤ 0) : v97StepJet n x = 0 := by
  have he : v97Step =ᶠ[nhds x] (fun _ : ℝ => 0) := by
    filter_upwards [Iio_mem_nhds (show x < (1:ℝ)/3 by linarith)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by change y < (1:ℝ)/3 at hy; linarith)
  rw [show v97StepJet n x = iteratedDeriv n (fun _ : ℝ => 0) x from he.iteratedDeriv_eq n]
  simp

theorem v97_step_right (n : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    v97StepJet n x = if n=0 then 1 else 0 := by
  have he : v97Step =ᶠ[nhds x] (fun _ : ℝ => 1) := by
    filter_upwards [Ioi_mem_nhds (show (2:ℝ)/3 < x by linarith)] with y hy
    exact Real.smoothTransition.one_of_one_le (by change (2:ℝ)/3 < y at hy; linarith)
  rw [show v97StepJet n x = iteratedDeriv n (fun _ : ℝ => 1) x from he.iteratedDeriv_eq n]
  cases n <;> simp

theorem v97_phi_odd (x : ℝ) : v97Phi (-x) = -v97Phi x := by
  unfold v97Phi
  rw [show (-x)^2 = x^2 by ring]
  ring

theorem v97_phi_third_at_zero : v97PhiJet 3 0 = 6 := by
  have he : v97Phi =ᶠ[nhds (0:ℝ)] (fun x : ℝ => x^3) := by
    filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num)
      (show (0:ℝ)<1 by norm_num)] with y hy
    have h : 1 ≤ 4-y^2 := by
      have h1 : -1 < y := hy.1
      have h2 : y < 1 := hy.2
      nlinarith [mul_nonneg (sub_nonneg.mpr h2.le) (show 0 ≤ y+1 by linarith)]
    simp [v97Phi, Real.smoothTransition.one_of_one_le h]
  rw [show v97PhiJet 3 0 = iteratedDeriv 3 (fun x : ℝ => x^3) 0 from he.iteratedDeriv_eq 3]
  norm_num [iteratedDeriv_fun_pow_zero]

theorem v97_phi_jet_support (n : ℕ) (x : ℝ) (hx : 3 ≤ |x|) : v97PhiJet n x = 0 := by
  have hnear : {y : ℝ | 2 < |y|} ∈ nhds x :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds (by change 2 < |x|; linarith)
  have he : v97Phi =ᶠ[nhds x] (fun _ : ℝ => 0) := by
    filter_upwards [hnear] with y hy
    change 2 < |y| at hy
    have hh : 0 ≤ y^2-4 := by
      rw [← sq_abs y]
      nlinarith [sq_nonneg (|y|-2)]
    simp [v97Phi, Real.smoothTransition.zero_of_nonpos (by linarith : 4-y^2 ≤ 0)]
  rw [show v97PhiJet n x = iteratedDeriv n (fun _ : ℝ => 0) x from he.iteratedDeriv_eq n]
  simp

/-- The derivative used in the scale primitive is even. -/
theorem v97_phi_third_even (x : ℝ) : v97PhiJet 3 (-x) = v97PhiJet 3 x := by
  have he : (fun t => v97Phi (-t)) = fun t => -v97Phi t := funext v97_phi_odd
  have h := iteratedDeriv_comp_neg 3 v97Phi x
  rw [he] at h
  have hn : iteratedDeriv 3 (fun t => -v97Phi t) x = -iteratedDeriv 3 v97Phi x := by
    simp
  rw [hn] at h
  norm_num [smul_eq_mul] at h
  exact neg_injective h.symm

/-- The concrete scale multiplier converges to the nonzero coefficient
6; the spatial local-estimate-to-window bound remains open. -/
theorem v97_concrete_scale_limit (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun n => outerScaleMultiplier (v97PhiJet 3) n t) atTop (nhds 6) := by
  have hc : Continuous (v97PhiJet 3) :=
    ContDiff.continuous_iteratedDeriv 3 (v97_phi_smooth 3) (by rfl)
  have h := outer_scale_multiplier_tendsto (v97PhiJet 3) 3 hc
    (fun t ht => v97_phi_jet_support 3 t ht.le) t ht
  simpa only [v97_phi_third_at_zero] using h

/-- The two independent step-tail hypotheses of V96 are now supplied
by a concrete Mathlib smooth function, not by assumed jets. -/
theorem v97_concrete_spatial_sum (X S : ℝ) :
    ∃ m0 : ℤ, ∃ N : ℕ,
      (∑ i ∈ Finset.range N,
        outerKernel (outerPartitionJet v97StepJet) v97PhiJet
          (X-(m0 : ℝ)-(i : ℝ)) S) = v97PhiJet 4 S ∧
      ∀ m : ℤ, m < m0 ∨ m0+(N : ℤ) ≤ m →
        outerKernel (outerPartitionJet v97StepJet) v97PhiJet (X-(m : ℝ)) S = 0 := by
  exact outer_kernel_spatial_sum_from_step v97StepJet v97PhiJet
    v97_step_left v97_step_right X S

/-- Genuine whole-line cancellation of the concrete smooth kernel. -/
theorem v97_concrete_marginals :
    HasZeroProgressionMarginals
      (fun X S => (outerKernel (outerPartitionJet v97StepJet) v97PhiJet X S : ℂ)) := by
  apply outer_kernel_zero_marginals _ _ _ _ 3 (by norm_num) v97_phi_jet_support
  · exact outer_partition_derivative v97StepJet (v97_smooth_jet_derivative v97Step v97_step_smooth)
  · exact v97_smooth_jet_derivative v97Phi v97_phi_smooth

end OpenAI086.Native
#print axioms OpenAI086.Native.v97_phi_third_at_zero
#print axioms OpenAI086.Native.v97_concrete_spatial_sum
#print axioms OpenAI086.Native.v97_concrete_marginals

#print axioms OpenAI086.Native.v97_phi_third_even
#print axioms OpenAI086.Native.v97_concrete_scale_limit

/-! V105: quantitative exponential-bump calculus (positive branch).
The derivative is computed from its actual exponential formula. This is
not yet the reciprocal/composition estimate for Real.smoothTransition.
All proof bodies below are candidates; compilation is deferred. -/
namespace OpenAI086.Native
open Filter Set Topology

/-- A finite sum of monomials represents a polynomial in 1/x. -/
abbrev V105BumpTerms := List (ℝ × ℕ)

def v105BumpEval (x : ℝ) : V105BumpTerms → ℝ
  | [] => 0
  | (c,k)::l => c * x⁻¹ ^ k * Real.exp (-x⁻¹) + v105BumpEval x l

/-- d/dx [c x^(-k) exp(-1/x)] is the sum of the two listed terms.
Zero coefficients are retained, making the recursion uniform at k=0. -/
def v105BumpNext : V105BumpTerms → V105BumpTerms
  | [] => []
  | (c,k)::l => (c,k+2)::(-c*(k:ℝ),k+1)::v105BumpNext l

def v105BumpTerms : ℕ → V105BumpTerms
  | 0 => [(1,0)]
  | n+1 => v105BumpNext (v105BumpTerms n)

def v105BumpMass : V105BumpTerms → ℝ
  | [] => 0
  | (c,_)::l => |c| + v105BumpMass l

def v105ExpBump (x : ℝ) : ℝ := if 0 < x then Real.exp (-x⁻¹) else 0

theorem v105_bump_mass_nonneg (l : V105BumpTerms) : 0 ≤ v105BumpMass l := by
  induction l with
  | nil => simp [v105BumpMass]
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    exact add_nonneg (abs_nonneg c) ih

theorem v105_bump_next_degree (l : V105BumpTerms) (d : ℕ)
    (h : ∀ a ∈ l, a.2 ≤ d) : ∀ a ∈ v105BumpNext l, a.2 ≤ d+2 := by
  induction l with
  | nil => simp [v105BumpNext]
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    have hk := h (c,k) (by simp)
    have hl : ∀ b ∈ l, b.2 ≤ d := fun b hb => h b (by simp [hb])
    intro b hb
    simp only [v105BumpNext, List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · simp only [Prod.snd_mk] at hk ⊢; omega
    · simp only [Prod.snd_mk] at hk ⊢; omega
    · exact ih hl b hb

theorem v105_bump_terms_degree (n : ℕ) : ∀ a ∈ v105BumpTerms n, a.2 ≤ 2*n := by
  induction n with
  | zero => simp [v105BumpTerms]
  | succ n ih =>
    intro a ha
    have h := v105_bump_next_degree (v105BumpTerms n) (2*n) ih a ha
    omega

/-- One derivative multiplies coefficient mass by at most d+1. -/
theorem v105_bump_next_mass (l : V105BumpTerms) (d : ℕ)
    (h : ∀ a ∈ l, a.2 ≤ d) :
    v105BumpMass (v105BumpNext l) ≤ ((d:ℝ)+1)*v105BumpMass l := by
  induction l with
  | nil => simp [v105BumpNext, v105BumpMass]
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    have hk : (k:ℝ) ≤ d := by exact_mod_cast h (c,k) (by simp)
    have hl : ∀ b ∈ l, b.2 ≤ d := fun b hb => h b (by simp [hb])
    have hm := ih hl
    simp only [v105BumpNext, v105BumpMass, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
    nlinarith [mul_nonneg (abs_nonneg c) (sub_nonneg.mpr hk)]

/-- The recurrence gives the simple bound 2^n n!, independent of x. -/
theorem v105_bump_terms_mass (n : ℕ) :
    v105BumpMass (v105BumpTerms n) ≤ (2:ℝ)^n * (n.factorial:ℝ) := by
  induction n with
  | zero => norm_num [v105BumpTerms,v105BumpMass]
  | succ n ih =>
    have h := v105_bump_next_mass (v105BumpTerms n) (2*n) (v105_bump_terms_degree n)
    change v105BumpMass (v105BumpNext (v105BumpTerms n)) ≤ _
    calc
      _ ≤ ((2:ℝ)*(n:ℝ)+1)*v105BumpMass (v105BumpTerms n) := by simpa using h
      _ ≤ ((2:ℝ)*(n:ℝ)+1)*((2:ℝ)^n*(n.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (2:ℝ)^(n+1)*((n+1).factorial:ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
        nlinarith [show 0 ≤ (2:ℝ)^n*(n.factorial:ℝ) by positivity]

/-- The derivative formula holds at each positive physical coordinate. -/
theorem v105_bump_monomial_deriv (c : ℝ) (k : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => c*y⁻¹^k*Real.exp (-y⁻¹))
      (c*x⁻¹^(k+2)*Real.exp (-x⁻¹) + (-c*(k:ℝ))*x⁻¹^(k+1)*Real.exp (-x⁻¹)) x := by
  have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-x⁻¹^2) x := by
    convert (hasDerivAt_id x).inv hx.ne' using 1 <;> simp [div_eq_mul_inv,inv_pow]
  have he := hi.neg.exp
  have hp := (hi.pow k).const_mul c
  convert hp.mul he using 1 <;>
    first
    | rfl
    | (cases k with
       | zero => simp <;> ring
       | succ k => simp only [Nat.cast_succ, Nat.succ_sub_one, pow_succ] <;> ring)

theorem v105_bump_eval_deriv (l : V105BumpTerms) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => v105BumpEval y l) (v105BumpEval x (v105BumpNext l)) x := by
  induction l with
  | nil => simpa [v105BumpEval,v105BumpNext] using (hasDerivAt_const x (0:ℝ))
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    convert (v105_bump_monomial_deriv c k x hx).add ih using 1 <;>
      simp [v105BumpEval,v105BumpNext,add_assoc]

/-- Actual iterated derivatives, not merely formal polynomials. The
local equality on the open positive half-line suffices for every order. -/
theorem v105_bump_derivative_formula (n : ℕ) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv n v105ExpBump x = v105BumpEval x (v105BumpTerms n) := by
  induction n generalizing x with
  | zero => simp [v105ExpBump,hx,v105BumpTerms,v105BumpEval]
  | succ n ih =>
    have he : iteratedDeriv n v105ExpBump =ᶠ[nhds x]
        (fun y => v105BumpEval y (v105BumpTerms n)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih y hy
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (v105_bump_eval_deriv (v105BumpTerms n) x hx).deriv

/-- Elementary exponential domination, with no asymptotic hypothesis.
For u>=0 and k>0, u^k <= k^k exp(u), by raising u/k <= exp(u/k)
to the kth power. -/
theorem v105_exp_monomial_le (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    u^k * Real.exp (-u) ≤ (k:ℝ)^k := by
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero,one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h : u/(k:ℝ) ≤ Real.exp (u/(k:ℝ)) := by
    linarith [Real.add_one_le_exp (u/(k:ℝ))]
  have hp := pow_le_pow_left₀ (div_nonneg hu hk'.le) h k
  have hexp : Real.exp (u/(k:ℝ))^k = Real.exp u := by
    rw [← Real.exp_nat_mul]
    congr 1 <;> field_simp
  rw [div_pow, hexp] at hp
  have h1 := (div_le_iff₀ (pow_pos hk' k)).mp hp
  calc
    _ ≤ (Real.exp u * (k:ℝ)^k)*Real.exp (-u) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (k:ℝ)^k := by rw [Real.exp_neg]; field_simp [Real.exp_ne_zero]

/-- Uniform bound for a derivative polynomial with degree at most d. -/
theorem v105_bump_eval_bound (l : V105BumpTerms) (d : ℕ) (x : ℝ) (hx : 0 < x)
    (hd : ∀ a ∈ l, a.2 ≤ d) :
    |v105BumpEval x l| ≤ v105BumpMass l * ((d:ℝ)+1)^d := by
  have hbase : 1 ≤ (d:ℝ)+1 := by positivity
  induction l with
  | nil => simp [v105BumpEval,v105BumpMass]
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    have hk : k ≤ d := hd (c,k) (by simp)
    have hk' : (k:ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast (show k ≤ d+1 by omega)
    have h1 : (k:ℝ)^k ≤ ((d:ℝ)+1)^d :=
      (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' k).trans (pow_le_pow_right₀ hbase hk)
    have hm := (v105_exp_monomial_le x⁻¹ (inv_nonneg.mpr hx.le) k).trans h1
    have hl : ∀ b ∈ l, b.2 ≤ d := fun b hb => hd b (by simp [hb])
    calc
      _ ≤ |c*x⁻¹^k*Real.exp (-x⁻¹)| + |v105BumpEval x l| := by
        simpa only [v105BumpEval] using abs_add_le _ _
      _ ≤ |c|*((d:ℝ)+1)^d + v105BumpMass l*((d:ℝ)+1)^d := by
        apply add_le_add _ (ih hl)
        rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) _),
          abs_of_pos (Real.exp_pos _),mul_assoc]
        exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = _ := by simp only [v105BumpMass]; ring

/-- A quantitative all-order estimate for the actual exponential bump
on its positive branch. Boundary smoothness and the quotient construction
of the smooth transition are separate subsequent obligations. -/
theorem v105_exp_bump_positive_gevrey (n : ℕ) (x : ℝ) (hx : 0 < x) :
    |iteratedDeriv n v105ExpBump x| ≤
      (2:ℝ)^n*(n.factorial:ℝ)*(((2*n:ℕ):ℝ) + 1)^(2*n) := by
  rw [v105_bump_derivative_formula n x hx]
  exact (v105_bump_eval_bound _ (2*n) x hx (v105_bump_terms_degree n)).trans
    (mul_le_mul_of_nonneg_right (v105_bump_terms_mass n) (by positivity))

end OpenAI086.Native
#print axioms OpenAI086.Native.v105_bump_derivative_formula
#print axioms OpenAI086.Native.v105_exp_bump_positive_gevrey

namespace OpenAI086.Native
open Filter Set Topology

/-- Two extra powers of the reciprocal give a uniform quadratic
vanishing estimate for each monomial on approach to the origin. -/
theorem v105_exp_monomial_vanish (x : ℝ) (hx : 0 < x) (k : ℕ) :
    x⁻¹^k * Real.exp (-x⁻¹) ≤ ((k:ℝ)+2)^(k+2)*x^2 := by
  have h := v105_exp_monomial_le x⁻¹ (inv_nonneg.mpr hx.le) (k+2)
  have he : x⁻¹^(k+2)*Real.exp (-x⁻¹)*x^2 = x⁻¹^k*Real.exp (-x⁻¹) := by
    rw [pow_add, inv_pow]; field_simp [hx.ne'] <;> ring
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg x)
  rw [he] at hh
  simpa [Nat.cast_add] using hh

theorem v105_bump_eval_vanish (l : V105BumpTerms) (d : ℕ) (x : ℝ) (hx : 0 < x)
    (hd : ∀ a ∈ l, a.2 ≤ d) :
    |v105BumpEval x l| ≤ v105BumpMass l * ((d:ℝ)+2)^(d+2)*x^2 := by
  induction l with
  | nil => simp [v105BumpEval,v105BumpMass]
  | cons a l ih =>
    rcases a with ⟨c,k⟩
    have hk : k ≤ d := hd (c,k) (by simp)
    have hk' : (k:ℝ)+2 ≤ (d:ℝ)+2 := by exact_mod_cast Nat.add_le_add_right hk 2
    have hb : ((k:ℝ)+2)^(k+2) ≤ ((d:ℝ)+2)^(d+2) :=
      (pow_le_pow_left₀ (by positivity) hk' _).trans
        (pow_le_pow_right₀ (by positivity) (Nat.add_le_add_right hk 2))
    have hm := (v105_exp_monomial_vanish x hx k).trans
      (mul_le_mul_of_nonneg_right hb (sq_nonneg x))
    have hl : ∀ b ∈ l, b.2 ≤ d := fun b hb => hd b (by simp [hb])
    calc
      _ ≤ |c*x⁻¹^k*Real.exp (-x⁻¹)| + |v105BumpEval x l| := by
        simpa only [v105BumpEval] using abs_add_le _ _
      _ ≤ |c|*(((d:ℝ)+2)^(d+2)*x^2) + v105BumpMass l*((d:ℝ)+2)^(d+2)*x^2 := by
        apply add_le_add _ (ih hl)
        rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) _),
          abs_of_pos (Real.exp_pos _),mul_assoc]
        exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = _ := by simp only [v105BumpMass]; ring

/-- Quantified boundary decay of every actual positive-branch derivative. -/
theorem v105_bump_jet_vanish (n : ℕ) (x : ℝ) (hx : 0 < x) :
    |iteratedDeriv n v105ExpBump x| ≤
      v105BumpMass (v105BumpTerms n)*(((2*n:ℕ):ℝ)+2)^(2*n+2)*x^2 := by
  rw [v105_bump_derivative_formula n x hx]
  exact v105_bump_eval_vanish _ (2*n) x hx (v105_bump_terms_degree n)

theorem v105_bump_negative_jet (n : ℕ) (x : ℝ) (hx : x < 0) :
    iteratedDeriv n v105ExpBump x = 0 := by
  have he : v105ExpBump =ᶠ[nhds x] (fun _ : ℝ => 0) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [v105ExpBump,not_lt_of_ge hy.le]
  rw [he.iteratedDeriv_eq n]
  simp

theorem v105_bump_nonneg (x : ℝ) : 0 ≤ v105ExpBump x := by
  unfold v105ExpBump
  split <;> positivity

/-- The standard smooth transition denominator is bounded away from
zero on the entire real line; no compactness-dependent constant. -/
theorem v105_transition_denom_lower (x : ℝ) :
    Real.exp (-2) ≤ v105ExpBump x + v105ExpBump (1-x) := by
  have hlarge (y : ℝ) (hy : (1:ℝ)/2 ≤ y) : Real.exp (-2) ≤ v105ExpBump y := by
    have hp : 0 < y := by linarith
    rw [v105ExpBump,if_pos hp]
    apply Real.exp_le_exp.mpr
    have hi : y⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hp]; linarith
    linarith
  by_cases hx : (1:ℝ)/2 ≤ x
  · linarith [hlarge x hx,v105_bump_nonneg (1-x)]
  · linarith [hlarge (1-x) (by linarith),v105_bump_nonneg x]

end OpenAI086.Native
#print axioms OpenAI086.Native.v105_bump_jet_vanish
#print axioms OpenAI086.Native.v105_transition_denom_lower

/-! V106: quantitative calculus on the actual cutoff functions. The
fixed-horizon bounds keep polynomial dependence on the requested order,
not an exponential-in-order base. Compilation deliberately deferred. -/
namespace OpenAI086.Native
open Filter Set Topology
open scoped BigOperators

/-- Identify the explicit V105 bump with the already smooth Mathlib bump. -/
theorem v106_bump_eq_glue : v105ExpBump = expNegInvGlue := by
  funext x
  by_cases h : 0 < x
  · simp [v105ExpBump,expNegInvGlue,h,not_le.mpr h]
  · simp [v105ExpBump,expNegInvGlue,h,le_of_not_gt h]

theorem v106_bump_smooth (n : ℕ) : ContDiff ℝ n v105ExpBump := by
  rw [v106_bump_eq_glue]
  exact expNegInvGlue.contDiff

/-- All jets vanish at the boundary, by continuity and vanishing on
an open half-line. No analyticity is asserted. -/
theorem v106_bump_zero_jet (n : ℕ) : iteratedDeriv n v105ExpBump 0 = 0 := by
  have hc : Continuous (iteratedDeriv n v105ExpBump) :=
    ContDiff.continuous_iteratedDeriv n (v106_bump_smooth n) (by rfl)
  have hs : IsClosed {x : ℝ | iteratedDeriv n v105ExpBump x = 0} :=
    isClosed_eq hc continuous_const
  have hi : Iio (0:ℝ) ⊆ {x : ℝ | iteratedDeriv n v105ExpBump x = 0} :=
    fun x hx => v105_bump_negative_jet n x hx
  have hz : (0:ℝ) ∈ closure (Iio (0:ℝ)) := by rw [closure_Iio]; exact le_rfl
  exact closure_minimal hi hs hz

theorem v106_bump_global_gevrey (n : ℕ) (x : ℝ) :
    |iteratedDeriv n v105ExpBump x| ≤
      (2:ℝ)^n*(n.factorial:ℝ)*(((2*n:ℕ):ℝ)+1)^(2*n) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [v105_bump_negative_jet n x h,abs_zero]; positivity
  · rw [v106_bump_zero_jet,abs_zero]; positivity
  · exact v105_exp_bump_positive_gevrey n x h

/-- One polynomial base works for all orders up to N. -/
def v106BumpBase (N : ℕ) : ℝ := 2*(2*(N:ℝ)+2)^3

theorem v106_bump_base_ge (N : ℕ) : 1 ≤ v106BumpBase N := by
  unfold v106BumpBase
  have h : (2:ℝ) ≤ 2*(N:ℝ)+2 := by linarith [Nat.cast_nonneg N]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 3
  norm_num at hpow
  linarith

theorem v106_factorial_bound (k : ℕ) : (k.factorial:ℝ) ≤ ((k:ℝ)+1)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have h : ((k:ℝ)+1)^k ≤ ((k:ℝ)+1+1)^k :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ ((k:ℝ)+1)*(((k:ℝ)+1+1)^k) :=
        mul_le_mul_of_nonneg_left (ih.trans h) (by positivity)
      _ ≤ _ := by
        rw [mul_comm ((k:ℝ)+1)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem v106_bump_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |iteratedDeriv k v105ExpBump x| ≤ v106BumpBase N ^ k := by
  have hcast : (k:ℝ) ≤ N := by exact_mod_cast hk
  have h1 : (k.factorial:ℝ) ≤ (2*(N:ℝ)+2)^k :=
    (v106_factorial_bound k).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have h2 : (((2*k:ℕ):ℝ)+1)^(2*k) ≤ (2*(N:ℝ)+2)^(2*k) :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  calc
    _ ≤ (2:ℝ)^k*(k.factorial:ℝ)*(((2*k:ℕ):ℝ)+1)^(2*k) :=
      v106_bump_global_gevrey k x
    _ ≤ (2:ℝ)^k*(2*(N:ℝ)+2)^k*(2*(N:ℝ)+2)^(2*k) := by
      gcongr
    _ = _ := by
      unfold v106BumpBase
      rw [mul_pow, pow_mul (2*(N:ℝ)+2) 3 k]
      have he : (2*(N:ℝ)+2)^k*(2*(N:ℝ)+2)^(2*k) = (2*(N:ℝ)+2)^(3*k) := by
        rw [← pow_add]; congr 1; omega
      calc
        _ = (2:ℝ)^k*((2*(N:ℝ)+2)^k*(2*(N:ℝ)+2)^(2*k)) := by ring
        _ = _ := by rw [he]

/-- A finite-horizon product estimate. The factor is exponential only
in the derivative order, not in its square. -/
theorem v106_product_horizon (f g : ℝ → ℝ) (N k : ℕ) (hk : k ≤ N)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (A M K : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (x : ℝ)
    (bf : ∀ i ≤ N, |iteratedDeriv i f x| ≤ M*A^i)
    (bg : ∀ i ≤ N, |iteratedDeriv i g x| ≤ K*A^i) :
    |iteratedDeriv k (fun y => f y*g y) x| ≤ M*K*((k:ℝ)+1)*(2*A)^k := by
  rw [iteratedDeriv_fun_mul (hf k).contDiffAt (hg k).contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),
        |(k.choose i:ℝ)*iteratedDeriv i f x*iteratedDeriv (k-i) g x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (k+1), M*K*(2*A)^k := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have hchoose : (k.choose i:ℝ) ≤ (2:ℝ)^k := by
        exact_mod_cast Nat.choose_le_two_pow k i
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (2:ℝ)^k*(M*A^i)*(K*A^(k-i)) := by
          exact mul_le_mul (mul_le_mul hchoose (bf i (hik.trans hk))
            (abs_nonneg _) (by positivity)) (bg (k-i) (by omega))
            (abs_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_pow]
          have he : A^i*A^(k-i) = A^k := by rw [← pow_add,Nat.add_sub_of_le hik]
          calc
            _ = M*K*(2:ℝ)^k*(A^i*A^(k-i)) := by ring
            _ = _ := by rw [he]; ring
    _ = _ := by simp [Finset.sum_const]; ring

/-- Leibniz recurrence for the reciprocal at every positive order. -/
theorem v106_inverse_recurrence (f : ℝ → ℝ)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hnz : ∀ x, f x ≠ 0)
    (n : ℕ) (x : ℝ) :
    f x * iteratedDeriv (n+1) (fun y => (f y)⁻¹) x =
      -(∑ i ∈ Finset.range (n+1),
        ((n+1).choose (i+1):ℝ)*iteratedDeriv (i+1) f x*
          iteratedDeriv (n-i) (fun y => (f y)⁻¹) x) := by
  have hg : ∀ k : ℕ, ContDiff ℝ k (fun y => (f y)⁻¹) :=
    fun k => (hf k).inv hnz
  have he : (fun y => f y * (f y)⁻¹) = fun _ : ℝ => (1:ℝ) := by
    funext y; simp [hnz y]
  have h := iteratedDeriv_fun_mul (hf (n+1)).contDiffAt (hg (n+1)).contDiffAt (x := x)
  rw [he,Finset.sum_range_succ'] at h
  simp only [iteratedDeriv_const,iteratedDeriv_zero,Nat.choose_zero_right,Nat.cast_one,
    one_mul,Nat.sub_zero,Nat.succ_ne_zero,Nat.add_one_ne_zero,if_false] at h
  have hs : (∑ i ∈ Finset.range (n+1),
      ((n+1).choose (i+1):ℝ)*iteratedDeriv (i+1) f x*
        iteratedDeriv (n+1-(i+1)) (fun y => (f y)⁻¹) x) =
      ∑ i ∈ Finset.range (n+1),
      ((n+1).choose (i+1):ℝ)*iteratedDeriv (i+1) f x*
        iteratedDeriv (n-i) (fun y => (f y)⁻¹) x := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show n+1-(i+1) = n-i by omega]
  rw [hs] at h
  linarith

/-- Quantitative reciprocal closure, with R polynomial in the finite
horizon N. A bounds the positive jets by A^i; C bounds the inverse of
f. The proof divides the Leibniz sum by the nonzero zero-order jet. -/
theorem v106_inverse_horizon (f : ℝ → ℝ) (N : ℕ) (A C : ℝ)
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hnz : ∀ x, f x ≠ 0) (x : ℝ)
    (h0 : |(f x)⁻¹| ≤ C)
    (hjets : ∀ i, 0 < i → i ≤ N → |iteratedDeriv i f x| ≤ A^i) :
    ∀ k ≤ N, |iteratedDeriv k (fun y => (f y)⁻¹) x| ≤
      C * (((N:ℝ)+1)^2*A*C)^k := by
  let R : ℝ := ((N:ℝ)+1)^2*A*C
  have hR : 0 < R := by dsimp [R]; positivity
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simpa using h0
    | succ n =>
      let T : ℝ := (N:ℝ)+1
      have hT : 1 ≤ T := by dsimp [T]; positivity
      have hTp : 0 < T := by linarith
      let S : ℝ := ∑ i ∈ Finset.range (n+1),
        ((n+1).choose (i+1):ℝ)*iteratedDeriv (i+1) f x*
          iteratedDeriv (n-i) (fun y => (f y)⁻¹) x
      have hr := v106_inverse_recurrence f hf hnz n x
      have he : iteratedDeriv (n+1) (fun y => (f y)⁻¹) x = -(f x)⁻¹*S := by
        change f x * _ = -S at hr
        calc
          _ = (f x)⁻¹*(f x*iteratedDeriv (n+1) (fun y => (f y)⁻¹) x) := by
            field_simp [hnz x]
          _ = _ := by rw [hr]; ring
      have hsum : |S| ≤ R^(n+1) := by
        calc
          _ ≤ ∑ i ∈ Finset.range (n+1),
              |((n+1).choose (i+1):ℝ)*iteratedDeriv (i+1) f x*
                iteratedDeriv (n-i) (fun y => (f y)⁻¹) x| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range (n+1), R^(n+1)/T := by
            apply Finset.sum_le_sum
            intro i hi
            have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
            have hiN : i+1 ≤ N := by omega
            have hch : ((n+1).choose (i+1):ℝ) ≤ T^(i+1) := by
              have hnat := Nat.choose_le_pow (n+1) (i+1)
              have hcast : ((n+1).choose (i+1):ℝ) ≤ ((n:ℝ)+1)^(i+1) := by
                exact_mod_cast hnat
              exact hcast.trans (pow_le_pow_left₀ (by positivity) (by dsimp [T]; exact_mod_cast (show n+1 ≤ N+1 by omega)) _)
            have hg := ih (n-i) (by omega) (by omega)
            change |iteratedDeriv (n-i) (fun y => (f y)⁻¹) x| ≤ C*R^(n-i) at hg
            rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
            apply (mul_le_mul (mul_le_mul hch (hjets (i+1) (by omega) hiN)
              (abs_nonneg _) (by positivity)) hg (abs_nonneg _) (by positivity)).trans
            apply (le_div_iff₀ hTp).mpr
            have hbase : 1 ≤ T*C := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hC)]
            have hp : T*C ≤ (T*C)^(i+1) := by
              simpa using (pow_le_pow_right₀ hbase (show 1 ≤ i+1 by omega))
            have hpow : R^(i+1)*R^(n-i) = R^(n+1) := by
              rw [← pow_add]; congr 1; omega
            calc
              _ = (T*A)^(i+1)*(T*C)*R^(n-i) := by rw [mul_pow]; ring
              _ ≤ (T*A)^(i+1)*(T*C)^(i+1)*R^(n-i) := by gcongr
              _ = R^(n+1) := by
                rw [← mul_pow, show (T*A)*(T*C) = R by dsimp [T,R]; ring,hpow]
          _ ≤ R^(n+1) := by
            simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
            have hnT : ((n+1:ℕ):ℝ) ≤ T := by
              dsimp [T]; exact_mod_cast (show n+1 ≤ N+1 by omega)
            calc
              _ ≤ T*(R^(n+1)/T) := mul_le_mul_of_nonneg_right hnT (by positivity)
              _ = _ := by field_simp [hTp.ne']
      rw [he,abs_mul,abs_neg]
      exact mul_le_mul h0 hsum (abs_nonneg _) (by linarith)

end OpenAI086.Native

namespace OpenAI086.Native
open Filter Set Topology
open scoped BigOperators

def v106Denom (x : ℝ) := v105ExpBump x + v105ExpBump (1-x)
def v106RecipBase (N : ℕ) : ℝ := ((N:ℝ)+1)^2*(2*v106BumpBase N)*Real.exp 2

theorem v106_denom_smooth (n : ℕ) : ContDiff ℝ n v106Denom := by
  exact (v106_bump_smooth n).add ((v106_bump_smooth n).comp (by fun_prop))

theorem v106_denom_nonzero (x : ℝ) : v106Denom x ≠ 0 :=
  (lt_of_lt_of_le (Real.exp_pos (-2)) (v105_transition_denom_lower x)).ne'

theorem v106_denom_inv_bound (x : ℝ) : |(v106Denom x)⁻¹| ≤ Real.exp 2 := by
  have h : 0 < v106Denom x := lt_of_lt_of_le (Real.exp_pos (-2)) (v105_transition_denom_lower x)
  rw [abs_of_pos (inv_pos.mpr h)]
  calc
    _ ≤ (Real.exp (-2))⁻¹ := (inv_le_inv₀ h (Real.exp_pos (-2))).mpr (v105_transition_denom_lower x)
    _ = _ := by rw [← Real.exp_neg]; norm_num

theorem v106_denom_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |iteratedDeriv k v106Denom x| ≤ 2*(v106BumpBase N)^k := by
  unfold v106Denom
  rw [iteratedDeriv_fun_add (v106_bump_smooth k).contDiffAt
    ((v106_bump_smooth k).comp (by fun_prop : ContDiff ℝ k (fun y : ℝ => 1-y))).contDiffAt,
    congrFun (iteratedDeriv_comp_const_sub k v105ExpBump 1) x,smul_eq_mul]
  calc
    _ ≤ |iteratedDeriv k v105ExpBump x| + |(-1:ℝ)^k*iteratedDeriv k v105ExpBump (1-x)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      linarith [v106_bump_horizon N k hk x,v106_bump_horizon N k hk (1-x)]

theorem v106_denom_inverse_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |iteratedDeriv k (fun y => (v106Denom y)⁻¹) x| ≤ Real.exp 2 * (v106RecipBase N)^k := by
  have hC : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  have hA : 1 ≤ 2*v106BumpBase N := by linarith [v106_bump_base_ge N]
  apply v106_inverse_horizon v106Denom N (2*v106BumpBase N) (Real.exp 2)
    hA hC v106_denom_smooth v106_denom_nonzero x (v106_denom_inv_bound x) _ k hk
  intro i hi hiN
  calc
    _ ≤ 2*(v106BumpBase N)^i := v106_denom_horizon N i hiN x
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_trans zero_le_one (v106_bump_base_ge N)) _)
      simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ i by omega))

theorem v106_recip_base_ge (N : ℕ) : v106BumpBase N ≤ v106RecipBase N := by
  have hN : 1 ≤ ((N:ℝ)+1)^2 := by nlinarith [sq_nonneg (N:ℝ),Nat.cast_nonneg N]
  have hC : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  have hB := v106_bump_base_ge N
  unfold v106RecipBase
  calc
    v106BumpBase N ≤ 1*(2*v106BumpBase N)*1 := by linarith
    _ ≤ _ := by gcongr

/-- This is the very same transition used by v97Step and v97Phi, not a
new cutoff requiring reconstruction of the partition of unity. -/
theorem v106_transition_identity : Real.smoothTransition =
    fun x => v105ExpBump x * (v106Denom x)⁻¹ := by
  funext x
  simp [Real.smoothTransition,v106Denom,v106_bump_eq_glue,div_eq_mul_inv]

theorem v106_transition_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |iteratedDeriv k Real.smoothTransition x| ≤
      Real.exp 2 * ((k:ℝ)+1)*(2*v106RecipBase N)^k := by
  have hR : 0 ≤ v106RecipBase N := le_trans (le_trans zero_le_one (v106_bump_base_ge N)) (v106_recip_base_ge N)
  rw [v106_transition_identity]
  have h := v106_product_horizon v105ExpBump (fun y => (v106Denom y)⁻¹) N k hk
    v106_bump_smooth (fun n => (v106_denom_smooth n).inv v106_denom_nonzero)
    (v106RecipBase N) 1 (Real.exp 2) hR (by norm_num) (Real.exp_pos _).le x
    (fun i hi => by
      simp only [one_mul]
      exact (v106_bump_horizon N i hi x).trans
        (pow_le_pow_left₀ (le_trans zero_le_one (v106_bump_base_ge N)) (v106_recip_base_ge N) _))
    (fun i hi => v106_denom_inverse_horizon N i hi x)
  simpa using h

theorem v106_step_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |v97StepJet k x| ≤ Real.exp 2*((k:ℝ)+1)*(6*v106RecipBase N)^k := by
  have he : v97Step = fun x => (fun y => Real.smoothTransition (y-1)) (3*x) := rfl
  rw [he,congrFun (iteratedDeriv_comp_const_mul
    (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ k (fun y : ℝ => y-1))) 3) x,
    congrFun (iteratedDeriv_comp_sub_const k Real.smoothTransition 1) (3*x),abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  calc
    _ ≤ (3:ℝ)^k*(Real.exp 2*((k:ℝ)+1)*(2*v106RecipBase N)^k) :=
      mul_le_mul_of_nonneg_left (v106_transition_horizon N k hk _) (by positivity)
    _ = _ := by rw [show 6*v106RecipBase N = 3*(2*v106RecipBase N) by ring,mul_pow]; ring

theorem v106_omega_horizon (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    |outerPartitionJet v97StepJet k x| ≤ 2*Real.exp 2*((k:ℝ)+1)*(6*v106RecipBase N)^k := by
  unfold outerPartitionJet
  calc
    _ ≤ |v97StepJet k x|+|v97StepJet k (x-1)| := v24_abs_sub_le _ _
    _ ≤ _ := by linarith [v106_step_horizon N k hk x,v106_step_horizon N k hk (x-1)]

end OpenAI086.Native

/-! V106: chain/product differentiation of the actual temporal cutoff.
Each term records a coefficient, an x-power, and a transition-jet order.
Both orders and coefficient mass grow only at the requisite polynomial
rate per derivative. -/
namespace OpenAI086.Native
open Filter Set Topology
open scoped BigOperators

abbrev V106PhiTerms := List (ℝ × ℕ × ℕ)

def v106PhiEval (x : ℝ) : V106PhiTerms → ℝ
  | [] => 0
  | (c,k,j)::l => c*x^k*iteratedDeriv j Real.smoothTransition (4-x^2) + v106PhiEval x l

def v106PhiNext : V106PhiTerms → V106PhiTerms
  | [] => []
  | (c,k,j)::l => (c*(k:ℝ),k-1,j)::(-2*c,k+1,j+1)::v106PhiNext l

def v106PhiTerms : ℕ → V106PhiTerms
  | 0 => [(1,3,0)]
  | n+1 => v106PhiNext (v106PhiTerms n)

def v106PhiMass : V106PhiTerms → ℝ
  | [] => 0
  | (c,_,_)::l => |c|+v106PhiMass l

theorem v106_phi_monomial_deriv (c : ℝ) (k j : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => c*y^k*iteratedDeriv j Real.smoothTransition (4-y^2))
      ((c*(k:ℝ))*x^(k-1)*iteratedDeriv j Real.smoothTransition (4-x^2) +
        (-2*c)*x^(k+1)*iteratedDeriv (j+1) Real.smoothTransition (4-x^2)) x := by
  have hp := ((hasDerivAt_id x).pow k).const_mul c
  have harg : HasDerivAt (fun y : ℝ => 4-y^2) (-2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_sub 4 using 1 <;> ring
  have hj := (v97_smooth_jet_derivative Real.smoothTransition
    (fun n => Real.smoothTransition.contDiff) j (4-x^2)).comp x harg
  convert hp.mul hj using 1 <;> simp [Function.comp_def,pow_succ] <;> ring

theorem v106_phi_eval_deriv (l : V106PhiTerms) (x : ℝ) :
    HasDerivAt (fun y => v106PhiEval y l) (v106PhiEval x (v106PhiNext l)) x := by
  induction l with
  | nil => simpa [v106PhiEval,v106PhiNext] using (hasDerivAt_const x (0:ℝ))
  | cons a l ih =>
    rcases a with ⟨c,k,j⟩
    convert (v106_phi_monomial_deriv c k j x).add ih using 1 <;>
      simp [v106PhiEval,v106PhiNext,add_assoc]

theorem v106_phi_jet_formula (n : ℕ) (x : ℝ) :
    v97PhiJet n x = v106PhiEval x (v106PhiTerms n) := by
  induction n generalizing x with
  | zero => simp [v106PhiTerms,v106PhiEval,v97Phi]
  | succ n ih =>
    have he : v97PhiJet n = fun y => v106PhiEval y (v106PhiTerms n) := funext ih
    change iteratedDeriv (n+1) v97Phi x = _
    rw [iteratedDeriv_succ,he]
    exact (v106_phi_eval_deriv (v106PhiTerms n) x).deriv

theorem v106_phi_next_orders (l : V106PhiTerms) (d r : ℕ)
    (h : ∀ a ∈ l, a.2.1 ≤ d ∧ a.2.2 ≤ r) :
    ∀ a ∈ v106PhiNext l, a.2.1 ≤ d+1 ∧ a.2.2 ≤ r+1 := by
  induction l with
  | nil => simp [v106PhiNext]
  | cons a l ih =>
    rcases a with ⟨c,k,j⟩
    have ha := h (c,k,j) (by simp)
    have hl : ∀ b ∈ l, b.2.1 ≤ d ∧ b.2.2 ≤ r := fun b hb => h b (by simp [hb])
    intro b hb
    simp only [v106PhiNext,List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · simp only [Prod.snd_mk,Prod.fst_mk] at ha ⊢; omega
    · simp only [Prod.snd_mk,Prod.fst_mk] at ha ⊢; omega
    · exact ih hl b hb

theorem v106_phi_terms_orders (n : ℕ) :
    ∀ a ∈ v106PhiTerms n, a.2.1 ≤ n+3 ∧ a.2.2 ≤ n := by
  induction n with
  | zero => simp [v106PhiTerms]
  | succ n ih =>
    intro a ha
    have hh := v106_phi_next_orders (v106PhiTerms n) (n+3) n ih a ha
    omega

theorem v106_phi_mass_nonneg (l : V106PhiTerms) : 0 ≤ v106PhiMass l := by
  induction l with
  | nil => simp [v106PhiMass]
  | cons a l ih =>
    rcases a with ⟨c,k,j⟩
    exact add_nonneg (abs_nonneg _) ih

theorem v106_phi_next_mass (l : V106PhiTerms) (d : ℕ)
    (h : ∀ a ∈ l, a.2.1 ≤ d) :
    v106PhiMass (v106PhiNext l) ≤ ((d:ℝ)+2)*v106PhiMass l := by
  induction l with
  | nil => simp [v106PhiNext,v106PhiMass]
  | cons a l ih =>
    rcases a with ⟨c,k,j⟩
    have hk : (k:ℝ) ≤ d := by exact_mod_cast h (c,k,j) (by simp)
    have hl : ∀ b ∈ l, b.2.1 ≤ d := fun b hb => h b (by simp [hb])
    have hm := ih hl
    simp only [v106PhiNext,v106PhiMass,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg k)]
    norm_num at *
    nlinarith [mul_nonneg (abs_nonneg c) (sub_nonneg.mpr hk)]

theorem v106_phi_terms_mass (N n : ℕ) (hn : n ≤ N) :
    v106PhiMass (v106PhiTerms n) ≤ ((N:ℝ)+5)^n := by
  induction n with
  | zero => norm_num [v106PhiTerms,v106PhiMass]
  | succ n ih =>
    have hcast : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
    have h := v106_phi_next_mass (v106PhiTerms n) (n+3)
      (fun a ha => (v106_phi_terms_orders n a ha).1)
    change v106PhiMass (v106PhiNext (v106PhiTerms n)) ≤ _
    calc
      _ ≤ ((n:ℝ)+5)*v106PhiMass (v106PhiTerms n) := by simpa using h
      _ ≤ ((N:ℝ)+5)*(((N:ℝ)+5)^n) := by
        apply mul_le_mul (by linarith) (ih (by omega)) (v106_phi_mass_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- Bound an actual differentiated term sum in the support of the
cutoff, using no derivative of order larger than N. -/
theorem v106_phi_eval_bound (l : V106PhiTerms) (d N : ℕ) (x B : ℝ)
    (hx : |x| ≤ 3) (hB : 0 ≤ B)
    (hd : ∀ a ∈ l, a.2.1 ≤ d ∧ a.2.2 ≤ N)
    (hj : ∀ j ≤ N, |iteratedDeriv j Real.smoothTransition (4-x^2)| ≤ B) :
    |v106PhiEval x l| ≤ v106PhiMass l * (3:ℝ)^d * B := by
  induction l with
  | nil => simp [v106PhiEval,v106PhiMass]
  | cons a l ih =>
    rcases a with ⟨c,k,j⟩
    have ha := hd (c,k,j) (by simp)
    have hk : |x|^k ≤ (3:ℝ)^d :=
      (pow_le_pow_left₀ (abs_nonneg _) hx _).trans
        (pow_le_pow_right₀ (by norm_num) ha.1)
    have hl : ∀ b ∈ l, b.2.1 ≤ d ∧ b.2.2 ≤ N := fun b hb => hd b (by simp [hb])
    calc
      _ ≤ |c*x^k*iteratedDeriv j Real.smoothTransition (4-x^2)| + |v106PhiEval x l| := by
        simpa only [v106PhiEval] using abs_add_le _ _
      _ ≤ |c|*(3:ℝ)^d*B + v106PhiMass l*(3:ℝ)^d*B := by
        apply add_le_add _ (ih hl)
        rw [abs_mul,abs_mul,abs_pow]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (hj j ha.2)
          (abs_nonneg _) (by positivity)
      _ = _ := by simp only [v106PhiMass]; ring

/-- A single explicit finite-horizon bound on all transition jets. -/
def v106TransitionBudget (N : ℕ) : ℝ := Real.exp 2*((N:ℝ)+1)*(2*v106RecipBase N)^N

theorem v106_transition_budget (N j : ℕ) (hj : j ≤ N) (x : ℝ) :
    |iteratedDeriv j Real.smoothTransition x| ≤ v106TransitionBudget N := by
  have hbase : 1 ≤ 2*v106RecipBase N := by
    linarith [v106_bump_base_ge N,v106_recip_base_ge N]
  have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
  refine (v106_transition_horizon N j hj x).trans ?_
  unfold v106TransitionBudget
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
    (pow_le_pow_right₀ hbase hj) (pow_nonneg (le_trans zero_le_one hbase) _) (by positivity)

def v106PhiBudget (N : ℕ) : ℝ := ((N:ℝ)+5)^N * (3:ℝ)^(N+3) * v106TransitionBudget N

theorem v106_phi_horizon (N n : ℕ) (hn : n ≤ N) (x : ℝ) :
    |v97PhiJet n x| ≤ v106PhiBudget N := by
  have hbase : 0 ≤ v106RecipBase N := le_trans (le_trans zero_le_one (v106_bump_base_ge N)) (v106_recip_base_ge N)
  have hB : 0 ≤ v106TransitionBudget N := by unfold v106TransitionBudget; positivity
  by_cases hx : |x| ≤ 3
  · rw [v106_phi_jet_formula]
    have he := v106_phi_eval_bound (v106PhiTerms n) (N+3) N x (v106TransitionBudget N)
      hx hB (fun a ha => by
        have hh := v106_phi_terms_orders n a ha
        omega) (fun j hj => v106_transition_budget N j hj (4-x^2))
    refine he.trans ?_
    unfold v106PhiBudget
    have hm := (v106_phi_terms_mass N n hn).trans
      (pow_le_pow_right₀ (by positivity : 1 ≤ (N:ℝ)+5) hn)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) hB
  · rw [v97_phi_jet_support n x (le_of_lt (lt_of_not_ge hx)),abs_zero]
    unfold v106PhiBudget
    positivity

def v106OmegaBudget (N : ℕ) : ℝ := 2*Real.exp 2*((N:ℝ)+1)*(6*v106RecipBase N)^N

theorem v106_omega_budget (N n : ℕ) (hn : n ≤ N) (x : ℝ) :
    |outerPartitionJet v97StepJet n x| ≤ v106OmegaBudget N := by
  have hb : 1 ≤ 6*v106RecipBase N := by linarith [v106_bump_base_ge N,v106_recip_base_ge N]
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
  refine (v106_omega_horizon N n hn x).trans ?_
  unfold v106OmegaBudget
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (pow_le_pow_right₀ hb hn) (pow_nonneg (le_trans zero_le_one hb) _) (by positivity)

end OpenAI086.Native
#print axioms OpenAI086.Native.v106_bump_zero_jet
#print axioms OpenAI086.Native.v106_inverse_horizon
#print axioms OpenAI086.Native.v106_transition_horizon
#print axioms OpenAI086.Native.v106_phi_jet_formula
#print axioms OpenAI086.Native.v106_phi_horizon
#print axioms OpenAI086.Native.v106_omega_budget
