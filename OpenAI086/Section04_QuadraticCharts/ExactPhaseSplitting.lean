import OpenAI086.Compat
import OpenAI086.Section04_QuadraticCharts.PolarProjector
import OpenAI086.PaperProofs.PaperProgressionSeparationAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! V213.2: actual phase algebra of Lemmas 4.4 and 4.5, pp.19–20.
No Fourier completeness, uniform derivative bound or absolute convergence
is assumed to follow from these identities alone. -/
noncomputable section
namespace OpenAI086
open scoped BigOperators

section Bilinear
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def v2132Sym (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E) : ℝ := (C u v+C v u)/2

def v2132Skew (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E) : ℝ := (C u v-C v u)/2

/-- The symmetric phase is a difference of three quadratic terms. -/
theorem v2132_symmetric_phase (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u n : E) :
    v2132Sym C u (u-n) = (v2132Sym C u u + v2132Sym C (u-n) (u-n) - v2132Sym C n n)/2 := by
  unfold v2132Sym
  simp only [map_sub, LinearMap.sub_apply]
  ring

/-- The skew phase splits off the fast-slow quadratic and the rational
linear phase attached to the selected slow lattice value N. -/
theorem v2132_skew_phase (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (uf us nf ns : E) (hiso : C uf nf = C nf uf) :
    v2132Skew C (uf+us) (uf+us-(nf+ns)) =
      v2132Skew C uf us - v2132Skew C uf ns +
      v2132Skew C us (uf+us-(nf+ns)) := by
  unfold v2132Skew
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hiso]
  ring

/-- Full phase decomposition at one lattice point. This is the algebra
used before the periodic Fourier expansion, not a finite approximation. -/
theorem v2132_full_phase_split (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (uf us nf ns : E) (hiso : C uf nf = C nf uf) :
    C (uf+us) (uf+us-(nf+ns)) =
      v2132Sym C (uf+us) (uf+us)/2 + v2132Skew C uf us - v2132Skew C uf ns +
      v2132Sym C (uf+us-(nf+ns)) (uf+us-(nf+ns))/2 +
      v2132Skew C us (uf+us-(nf+ns)) - v2132Sym C (nf+ns) (nf+ns)/2 := by
  have hs := v2132_symmetric_phase C (uf+us) (nf+ns)
  have ha := v2132_skew_phase C uf us nf ns hiso
  have he : C (uf+us) (uf+us-(nf+ns)) =
      v2132Sym C (uf+us) (uf+us-(nf+ns)) +
      v2132Skew C (uf+us) (uf+us-(nf+ns)) := by
    unfold v2132Sym v2132Skew
    ring
  linarith
end Bilinear

/-- Any two unequal points in q⁻¹ Z^d are separated in a coordinate
by at least 1/q. This justifies the equality cutoff in Lemma 4.4. -/
theorem v2132_slow_lattice_separation {d : ℕ} (q : ℕ) (hq : 0 < q)
    (a b : Fin d → ℤ) (hne : a ≠ b) :
    ∃ i, 1/(q:ℝ) ≤ |(a i:ℝ)/(q:ℝ)-(b i:ℝ)/(q:ℝ)| := by
  classical
  have hex : ∃ i, a i ≠ b i := by
    by_contra hn
    push_neg at hn
    exact hne (funext hn)
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,?_⟩
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hz := v20_nonzero_integer_abs_cast (a i-b i) (sub_ne_zero.mpr hi)
  rw [Int.cast_sub] at hz
  rw [← sub_div, abs_div, abs_of_pos hqr]
  exact div_le_div_of_nonneg_right hz hqr.le

/-- Exact Kronecker selector on the rational slow lattice. The cutoff
can be any smooth function with the paper's support and value at zero. -/
theorem v2132_equality_cutoff {d : ℕ} (q : ℕ) (hq : 0 < q)
    (E : (Fin d → ℝ) → ℂ) (hzero : E 0 = 1)
    (hsupp : ∀ w, (∃ i, 1/(3*(q:ℝ)) ≤ |w i|) → E w = 0)
    (a b : Fin d → ℤ) :
    E (fun i => (a i:ℝ)/(q:ℝ)-(b i:ℝ)/(q:ℝ)) = if a = b then 1 else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    simpa using hzero
  · rw [if_neg hab]
    apply hsupp
    obtain ⟨i,hi⟩ := v2132_slow_lattice_separation q hq a b hab
    refine ⟨i,?_⟩
    have hqr : (0:ℝ) < q := by exact_mod_cast hq
    have h : 1/(3*(q:ℝ)) ≤ 1/(q:ℝ) := by
      apply (div_le_div_iff₀ (by positivity : 0 < 3*(q:ℝ)) hqr).mpr
      linarith
    exact h.trans hi

/-- The symmetric quadratic residue phase is unchanged by a lattice shift
P0*m when P0/2 clears the denominators of the symmetric coefficient.
This uses actual integer coordinates. -/
theorem v2132_residue_quadratic {d : ℕ} (C : Fin d → Fin d → ℝ)
    (K : Fin d → Fin d → ℤ) (P : ℕ) (n m : Fin d → ℤ)
    (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*C i j) :
    ∃ z : ℤ,
      (∑ i, ∑ j, ((n i:ℝ)+2*(P:ℝ)*(m i:ℝ))*C i j*((n j:ℝ)+2*(P:ℝ)*(m j:ℝ)))/2 -
      (∑ i, ∑ j, (n i:ℝ)*C i j*(n j:ℝ))/2 = (z:ℝ) := by
  refine ⟨∑ i, ∑ j, (m i*K i j*n j+n i*K i j*m j+2*(P:ℤ)*m i*K i j*m j),?_⟩
  push_cast
  -- Move the factor 1/2 into each sum before expanding the lattice shift.
  simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hK]
  ring

/-- Exact lift relation in Lemma 4.5. The integer error k_j is not a
new free real parameter: it is determined by the three lattice lifts. -/
theorem v2132_progression_lift {d : ℕ} (θ : Fin d → ℝ)
    (x t : ℝ) (j a : ℤ) (mj ma mt : Fin d → ℤ) :
    ∀ i, (θ i*(x+(j:ℝ)*t)-(mj i:ℝ)) -
      (θ i*(x+(a:ℝ)*t)-(ma i:ℝ)) - ((j-a:ℤ):ℝ)*(θ i*t-(mt i:ℝ)) =
      ((ma i-mj i+(j-a)*mt i : ℤ):ℝ) := by
  intro i
  push_cast
  ring

end OpenAI086

namespace OpenAI086
open scoped BigOperators

/-- V236: the coefficient-counting step of Lemma 4.4. The actual
Fourier coefficient estimate and shell lattice-point count are premises,
not conclusions of this lemma. -/
theorem v236_shell_decay {I : Type*} (s : Finset I) (a : I → ℂ)
    (D C T : ℝ) (p q : ℕ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hcount : (s.card : ℝ) ≤ C*T^p)
    (hcoeff : ∀ i ∈ s, ‖a i‖ ≤ D/T^(p+q)) :
    ∑ i ∈ s, ‖a i‖ ≤ C*D/T^q := by
  have ht : 0 < T := by linarith
  have hd : 0 ≤ D/T^(p+q) := by positivity
  calc
    _ ≤ ∑ _i ∈ s, D/T^(p+q) := Finset.sum_le_sum hcoeff
    _ = (s.card : ℝ)*(D/T^(p+q)) := by simp [nsmul_eq_mul]
    _ ≤ (C*T^p)*(D/T^(p+q)) := mul_le_mul_of_nonneg_right hcount hd
    _ = C*D/T^q := by
      rw [pow_add]
      field_simp [ht.ne'] <;> ring

/-- Finite shell pooling with a uniform coefficient envelope; collisions
are handled by the triangle inequality, without injectivity of frequencies. -/
theorem v236_pool_envelope {I J : Type*} [Fintype I] [Fintype J]
    (a : I → J → ℂ) (M : ℝ) (h : ∀ i, ∑ j, ‖a i j‖ ≤ M) :
    ∑ j, ‖∑ i, a i j‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ j, ∑ i, ‖a i j‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact norm_sum_le _ _
    _ = ∑ i, ∑ j, ‖a i j‖ := Finset.sum_comm
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [nsmul_eq_mul]

/-- Uniform finite tail estimate for dyadic Fourier shells. A geometric
majorant with ratio at most 1/2 costs at most twice the first envelope. -/
theorem v236_finite_shell_tail (f : ℕ → ℝ) (M r : ℝ)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (hf : ∀ n, f n ≤ M*r^n) (N : ℕ) :
    ∑ n ∈ Finset.range N, f n ≤ 2*M*(1-r^N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hstep : M*r^N ≤ 2*M*r^N*(1-r) := by
      have h : 1 ≤ 2*(1-r) := by linarith
      calc
        M*r^N = M*r^N*1 := by ring
        _ ≤ M*r^N*(2*(1-r)) := mul_le_mul_of_nonneg_left h (mul_nonneg hM (pow_nonneg hr _))
        _ = _ := by ring
    nlinarith [hf N]

/-- The full absolute tail follows from the geometric majorant. This
handles summing the shells after the Fourier decay estimate is obtained. -/
theorem v236_infinite_shell_tail (f : ℕ → ℝ) (M r : ℝ)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (hf0 : ∀ n, 0 ≤ f n) (hf : ∀ n, f n ≤ M*r^n) :
    Summable f ∧ (∑' n, f n) ≤ 2*M := by
  have hr1 : r < 1 := by linarith
  have hg : Summable (fun n : ℕ => r^n) := summable_geometric_of_lt_one hr hr1
  have hmg : Summable (fun n : ℕ => M*r^n) := hg.mul_left M
  have hs : Summable f := Summable.of_nonneg_of_le hf0 hf hmg
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, M*r^n := tsum_le_tsum hf hs hmg
    _ = M/(1-r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1]; ring
    _ ≤ 2*M := (div_le_iff₀ (by linarith : 0 < 1-r)).mpr (by nlinarith [mul_nonneg hM (show 0 ≤ 1-2*r by linarith)])

end OpenAI086

namespace OpenAI086
open scoped BigOperators

/-- Common integer denominator for an actual coordinate of the frequency
sigma_N + Ps^T p / P1 + ell / P0 in the manuscript's periodic expansion.
The normal form below preserves the dependence on the integer Fourier
indices without imposing a bound on V. -/
theorem v236_frequency_denominator {d : ℕ} (n ell A B P1 P0 : ℤ)
    (b p : Fin d → ℤ) (hA : A ≠ 0) (hB : B ≠ 0)
    (h1 : P1 ≠ 0) (h0 : P0 ≠ 0) :
    let N := n*B*P1*P0 + (∑ j, b j*p j)*A*P0 + ell*A*B*P1
    (n:ℝ)/(A:ℝ) + (∑ j, (b j:ℝ)*(p j:ℝ))/((B:ℝ)*(P1:ℝ)) +
      (ell:ℝ)/(P0:ℝ) = (N:ℝ)/((A:ℝ)*(B:ℝ)*(P1:ℝ)*(P0:ℝ)) := by
  dsimp only
  have ha : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  have hb : (B:ℝ) ≠ 0 := by exact_mod_cast hB
  have hp1 : (P1:ℝ) ≠ 0 := by exact_mod_cast h1
  have hp0 : (P0:ℝ) ≠ 0 := by exact_mod_cast h0
  push_cast
  field_simp [ha,hb,hp1,hp0] <;> ring

end OpenAI086

namespace OpenAI086
open scoped BigOperators
open MeasureTheory

/-- The residue-class periodization used in Lemma 4.4, with the slow
variable retained as an independent parameter. The summand F includes
its amplitude, equality selector, and bounded phase. -/
noncomputable def v2361Periodization {d : ℕ} (P : ℤ) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) : ℂ :=
  ∑' n : Fin d → ℤ, F s (fun i => u i-((a i+P*n i : ℤ):ℝ))

/-- Exact horizontal periodicity by a bijective shift of the entire
integer lattice. No finite approximation or bound on u is needed. -/
theorem v2361_periodic_shift {d : ℕ} (P : ℤ) (a m : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) :
    v2361Periodization P a F s (fun i => u i+(P:ℝ)*(m i:ℝ)) =
      v2361Periodization P a F s u := by
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun n => n-m
      invFun := fun n => n+m
      left_inv := fun n => sub_add_cancel n m
      right_inv := fun n => add_sub_cancel_right n m }
  unfold v2361Periodization
  calc
    _ = ∑' n : Fin d → ℤ, F s (fun i => u i-((a i+P*(e n i) : ℤ):ℝ)) := by
      apply tsum_congr
      intro n
      congr 1
      funext i
      change u i+(P:ℝ)*(m i:ℝ)-((a i+P*n i:ℤ):ℝ) =
        u i-((a i+P*(n i-m i):ℤ):ℝ)
      push_cast
      ring
    _ = _ := e.tsum_eq _

/-- On a unit coordinate neighborhood of u0 the actual lattice sum is
one fixed finite sum, uniformly in the slow variable. This is the local
finiteness input to the smooth-periodization argument. -/
theorem v2361_local_finite {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (s u u0 : Fin d → ℝ) (R : ℝ)
    (hs : ∀ s w, F s w ≠ 0 → ∀ i, |w i| ≤ R)
    (hu : ∀ i, |u i-u0 i| ≤ 1) :
    (∑' n : Fin d → ℤ, F s (fun i => u i-(n i:ℝ))) =
      ∑ n ∈ v116LatticeBox u0 (R+1), F s (fun i => u i-(n i:ℝ)) := by
  classical
  apply tsum_eq_sum
  intro n hn
  by_contra h
  apply hn
  apply (v116_mem_lattice_box u0 (R+1) n).mpr
  intro i
  have ht := abs_add_le (u0 i-u i) (u i-(n i:ℝ))
  rw [show u0 i-u i+(u i-(n i:ℝ)) = u0 i-(n i:ℝ) by ring, abs_sub_comm (u0 i) (u i)] at ht
  linarith [hu i, hs s _ h i]

/-- Evaluation of the actual equality selector on a slow lattice point.
The residual slow coordinate is eliminated before Fourier expansion. -/
theorem v2361_slow_selector {d : ℕ} (q : ℕ) (hq : 0 < q)
    (E : (Fin d → ℝ) → ℂ) (hzero : E 0 = 1)
    (hsupp : ∀ w, (∃ i, 1/(3*(q:ℝ)) ≤ |w i|) → E w = 0)
    (s w N : Fin d → ℝ) (a b : Fin d → ℤ)
    (ha : ∀ i, s i-w i = (a i:ℝ)/(q:ℝ))
    (hb : ∀ i, N i = (b i:ℝ)/(q:ℝ)) :
    E (fun i => s i-w i-N i) = if a = b then 1 else 0 := by
  have he : (fun i => s i-w i-N i) =
      (fun i => (a i:ℝ)/(q:ℝ)-(b i:ℝ)/(q:ℝ)) := by
    funext i
    rw [ha, hb]
  rw [he]
  exact v2132_equality_cutoff q hq E hzero hsupp a b

/-- Fourier rate on the unit period. -/
noncomputable def v2362Rate (k : ℤ) : ℂ :=
  -((2 * Real.pi * (k:ℝ) : ℝ):ℂ) * Complex.I

noncomputable def v2362Mode (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (v2362Rate k * (x:ℂ))

theorem v2362_mode_phase (k : ℤ) (x : ℝ) :
    v2362Mode k x = v115Phase (-(k:ℝ)*x) := by
  unfold v2362Mode v2362Rate v115Phase
  congr 1
  push_cast
  ring

theorem v2362_mode_derivative (k : ℤ) (x : ℝ) :
    HasDerivAt (v2362Mode k) (v2362Rate k * v2362Mode k x) x := by
  have h := (Complex.hasDerivAt_exp (v2362Rate k * (x:ℂ))).comp (x:ℂ)
    ((hasDerivAt_id (x:ℂ)).const_mul (v2362Rate k))
  have hr := h.comp_ofReal
  simpa [v2362Mode, Function.comp_def, mul_comm] using hr

/-- The actual Fourier coefficient, not a proxy sequence. -/
noncomputable def v2362Coeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..1, f x * v2362Mode k x

/-- A single integration by parts on the unit period: both endpoint
terms cancel by periodicity. Uses Mathlib's analytic integration theorem. -/
theorem v2362_fourier_ibp (f df : ℝ → ℂ) (k : ℤ)
    (hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt f (df x) x)
    (hi : IntervalIntegrable df volume 0 1)
    (hp : f 1 = f 0) :
    v2362Coeff df k = -(v2362Rate k) * v2362Coeff f k := by
  have hm : Continuous (fun x : ℝ => v2362Rate k * v2362Mode k x) := by
    unfold v2362Mode
    fun_prop
  have hib := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
    (fun x _ => v2362_mode_derivative k x) hi (hm.intervalIntegrable 0 1)
  have h0 : v2362Mode k 0 = 1 := by
    rw [v2362_mode_phase, mul_zero, v115_phase_zero]
  have h1 : v2362Mode k 1 = 1 := by
    rw [v2362_mode_phase, mul_one, ← Int.cast_neg, v115_phase_int]
  rw [h0, h1, hp, sub_self, zero_sub] at hib
  have he : (fun x : ℝ => f x * (v2362Rate k * v2362Mode k x)) =
      (fun x : ℝ => v2362Rate k * (f x * v2362Mode k x)) := by
    funext x
    ring
  rw [he, intervalIntegral.integral_const_mul] at hib
  unfold v2362Coeff
  linear_combination hib

/-- Iteration of actual interval integration by parts for a periodic
coordinate derivative chain. The Gevrey estimates on this chain remain
separate from the Fourier identity. -/
theorem v2362_fourier_iterated (f : ℕ → ℝ → ℂ) (k : ℤ) (m : ℕ)
    (hd : ∀ n x, x ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (f n) (f (n+1) x) x)
    (hi : ∀ n, IntervalIntegrable (f (n+1)) volume 0 1)
    (hp : ∀ n, f n 1 = f n 0) :
    v2362Coeff (f m) k = (-(v2362Rate k))^m * v2362Coeff (f 0) k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [v2362_fourier_ibp (f m) (f (m+1)) k (hd m) (hi m) (hp m), ih, pow_succ]
    ring

/-- Decay from an actual coordinate derivative bound. The coefficient of
the m-th derivative is bounded separately using its L1 estimate. -/
theorem v2362_fourier_decay (f : ℕ → ℝ → ℂ) (k : ℤ) (m : ℕ) (M : ℝ)
    (hd : ∀ n x, x ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (f n) (f (n+1) x) x)
    (hi : ∀ n, IntervalIntegrable (f (n+1)) volume 0 1)
    (hp : ∀ n, f n 1 = f n 0)
    (hk : k ≠ 0) (hM : ‖v2362Coeff (f m) k‖ ≤ M) :
    ‖v2362Coeff (f 0) k‖ ≤ M/‖v2362Rate k‖^m := by
  have hkc : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hreal : 2 * Real.pi * (k:ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hkc
  have hc : ((2 * Real.pi * (k:ℝ) : ℝ):ℂ) ≠ 0 := by exact_mod_cast hreal
  have hrate : v2362Rate k ≠ 0 := by
    unfold v2362Rate
    exact mul_ne_zero (neg_ne_zero.mpr hc) Complex.I_ne_zero
  rw [v2362_fourier_iterated f k m hd hi hp, norm_mul, norm_pow, norm_neg] at hM
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hrate) _)).mpr
  simpa [mul_comm] using hM

/-- The unit Fourier mode has norm one, so a derivative supremum bound
controls its actual Fourier coefficient with no extra length factor. -/
theorem v2362_coeff_sup (f : ℝ → ℂ) (k : ℤ) (M : ℝ)
    (h : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖f x‖ ≤ M) :
    ‖v2362Coeff f k‖ ≤ M := by
  unfold v2362Coeff
  have hb : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖f x * v2362Mode k x‖ ≤ M := by
    intro x hx
    rw [norm_mul, v2362_mode_phase, v115_phase_norm, mul_one]
    exact h x hx
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

/-- Actual Fourier decay from a coordinate supremum bound on the m-th
periodic derivative, not an assumed Fourier-coefficient estimate. -/
theorem v2362_fourier_decay_sup (f : ℕ → ℝ → ℂ) (k : ℤ) (m : ℕ) (M : ℝ)
    (hd : ∀ n x, x ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (f n) (f (n+1) x) x)
    (hi : ∀ n, IntervalIntegrable (f (n+1)) volume 0 1)
    (hp : ∀ n, f n 1 = f n 0) (hk : k ≠ 0)
    (hM : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖f m x‖ ≤ M) :
    ‖v2362Coeff (f 0) k‖ ≤ M/‖v2362Rate k‖^m := by
  exact v2362_fourier_decay f k m M hd hi hp hk (v2362_coeff_sup (f m) k M hM)

/-- Pointwise horizontal chart phase cancellation of Lemma 4.5.
Each coordinate-pair contribution is treated with the actual progression
weights. Summation against the matrix entries preserves the identity. -/
theorem v2363_horizontal_separation (i a b x t U w d ka kb ki : ℝ)
    (hab : a ≠ b) :
    (U*(x+i*t))*(w+(i-a)*d+ki) +
      (i-b)/(b-a)*(U*(x+a*t))*(w+ka) +
      (a-i)/(b-a)*(U*(x+b*t))*(w+(b-a)*d+kb) =
    (i-a)*(i-b)*(U*t)*d +
      U*(x+i*t)*ki + (i-b)/(b-a)*U*(x+a*t)*ka +
      (a-i)/(b-a)*U*(x+b*t)*kb := by
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [h] <;> ring

/-- The residual linear phase is expressible in the two remaining slots,
with coefficients independent of the physical interval scale. -/
theorem v2363_linear_separation (a b x t p q : ℝ) (hab : a ≠ b) :
    p*x+q*t = ((b*p-q)/(b-a))*(x+a*t)+((q-a*p)/(b-a))*(x+b*t) := by
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [h] <;> ring

/-- Full ordinary quadratic plus linear phase, i.e. the dimension-zero
case of progression separation, with exactly three unimodular factors. -/
theorem v2363_pure_phase_product (i a b x t lam β : ℝ) (hab : a ≠ b) :
    v115Phase (lam*(x+i*t)^2+β*(x+i*t)) =
      v115Phase (-(i-b)/(b-a)*lam*(x+a*t)^2+β*(b-i)/(b-a)*(x+a*t)) *
      v115Phase (-(a-i)/(b-a)*lam*(x+b*t)^2+β*(i-a)/(b-a)*(x+b*t)) *
      v115Phase (lam*(i-a)*(i-b)*t^2) := by
  rw [← v115_phase_add, ← v115_phase_add]
  congr 1
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [h] <;> ring

end OpenAI086

namespace OpenAI086
open scoped BigOperators
open MeasureTheory

/-- Absolute summability on the actual index type, from a finite-shell
partition. The equivalence must enumerate every index exactly once;
constructing the dyadic lattice partition is a separate obligation. -/
theorem v2364_shell_partition_summable {I : Type*} {S : ℕ → Type*}
    [∀ n, Fintype (S n)] (e : (Σ n, S n) ≃ I) (a : I → ℂ)
    (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (h : ∀ n, ∑ j : S n, ‖a (e ⟨n,j⟩)‖ ≤ M*r^n) :
    Summable (fun i => ‖a i‖) ∧ (∑' i, ‖a i‖) ≤ 2*M := by
  let f : (Σ n, S n) → ℝ := fun i => ‖a (e i)‖
  let g : ℕ → ℝ := fun n => ∑ j : S n, ‖a (e ⟨n,j⟩)‖
  have hg := v236_infinite_shell_tail g M r hM hr hr2
    (fun n => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) h
  have hf : Summable f := by
    apply (summable_sigma_of_nonneg (f := f) (fun i => norm_nonneg _)).mpr
    refine ⟨fun n => (hasSum_fintype (fun j : S n => f ⟨n,j⟩)).summable, ?_⟩
    simpa [f, g, tsum_fintype] using hg.1
  refine ⟨e.summable_iff.mp hf, ?_⟩
  calc
    (∑' i : I, ‖a i‖) = ∑' i, f i := (e.tsum_eq (fun i : I => ‖a i‖)).symm
    _ = ∑' n, ∑' j : S n, f ⟨n,j⟩ := hf.tsum_sigma
    _ = ∑' n, g n := by simp [f, g, tsum_fintype]
    _ ≤ 2*M := hg.2

/-- Actual Fourier reconstruction on a finite-dimensional unit torus,
using Mathlib's completeness theorem. Absolute summability is a genuine
hypothesis on the integral coefficients of the continuous function. -/
theorem v2364_torus_reconstruction {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖)) :
    HasSum (fun n : d → ℤ => UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n) f := by
  exact UnitAddTorus.hasSum_mFourier_series_of_summable
    (Summable.of_norm_bounded h (fun _ => le_rfl))

/-- Pointwise reconstruction after evaluation on any torus point, not
an assumed equality of a chart and a proposed Fourier series. -/
theorem v2364_torus_pointwise {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖))
    (x : UnitAddTorus d) :
    (∑' n : d → ℤ, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n x) = f x := by
  exact (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (Summable.of_norm_bounded h (fun _ => le_rfl)) x).tsum_eq

/-- A uniform truncation estimate for the actual multidimensional Fourier
series. The omitted coefficient mass controls the supremum norm error. -/
theorem v2364_torus_truncation {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖))
    (s : Finset (d → ℤ)) :
    ‖f - ∑ n ∈ s, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n‖ ≤
      ∑' n : {n : d → ℤ // n ∉ s}, ‖UnitAddTorus.mFourierCoeff f n.1‖ := by
  let b : (d → ℤ) → C(UnitAddTorus d, ℂ) :=
    fun n => UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n
  have hs := v2364_torus_reconstruction f h
  have he := hs.summable.sum_add_tsum_subtype_compl s
  change (∑ n ∈ s, b n) + (∑' n : {n : d → ℤ // n ∉ s}, b n.1) = ∑' n, b n at he
  have ht : (∑' n, b n) = f := hs.tsum_eq
  rw [ht] at he
  have hd : f - ∑ n ∈ s, b n = ∑' n : {n : d → ℤ // n ∉ s}, b n.1 := by
    rw [← he, add_sub_cancel_left]
  change ‖f - ∑ n ∈ s, b n‖ ≤ _
  rw [hd]
  have hn : ∀ n, ‖b n‖ = ‖UnitAddTorus.mFourierCoeff f n‖ := by
    intro n
    simp [b, norm_smul, UnitAddTorus.mFourier_norm]
  have hc : Summable (fun n : {n : d → ℤ // n ∉ s} => ‖b n.1‖) := by
    simpa only [hn] using h.subtype (fun n => n ∉ s)
  simpa only [hn] using norm_tsum_le_tsum_norm hc

/-- The chart-frequency character on real lifts of the unit torus.
This identifies the library monomials with the manuscript convention. -/
theorem v2364_torus_real_lift {d : Type*} [Fintype d]
    (n : d → ℤ) (x : d → ℝ) :
    UnitAddTorus.mFourier n (fun j => (x j : UnitAddCircle)) =
      ∏ j, v115Phase ((n j : ℝ)*x j) := by
  change (∏ j, AddCircle.fourier (n j) (x j : UnitAddCircle)) = _
  apply Finset.prod_congr rfl
  intro j _
  rw [AddCircle.fourier_coe_apply]
  unfold v115Phase
  congr 1
  push_cast
  ring

/-- Bound the pointwise truncation uniformly after an arbitrary pullback
of the actual torus map, including the unbounded horizontal frequencies. -/
theorem v2364_chart_pullback_tail {d X : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖))
    (s : Finset (d → ℤ)) (u : X → UnitAddTorus d) (x : X) :
    ‖f (u x) - ∑ n ∈ s, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n (u x)‖ ≤
      ∑' n : {n : d → ℤ // n ∉ s}, ‖UnitAddTorus.mFourierCoeff f n.1‖ := by
  let g : C(UnitAddTorus d, ℂ) := f - ∑ n ∈ s, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n
  have hg := ContinuousMap.norm_coe_le_norm g (u x)
  have hb := v2364_torus_truncation f h s
  simpa [g] using hg.trans hb

/-- Combining two finite separated expansions, with the two remaining
physical slots and the time slot retained. No new chart factors are
assumed to be bounded by this identity alone. -/
theorem v2366_separated_product {I J : Type*}
    (s : Finset I) (t : Finset J) (c : I → ℂ) (e : J → ℂ)
    (A B Q : I → ℂ) (A' B' Q' : J → ℂ) :
    (∑ i ∈ s, c i * A i * B i * Q i) * (∑ j ∈ t, e j * A' j * B' j * Q' j) =
      ∑ i ∈ s, ∑ j ∈ t, (c i * e j) * (A i * A' j) * (B i * B' j) * (Q i * Q' j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end OpenAI086

namespace OpenAI086

/-- Coordinate derivative of a quadratic exponential with bounded
coefficients. This uses the actual analytic carrier, not a formal jet
recurrence postulated for the phase. -/
theorem v2365_quadratic_phase_derivative (a b c x : ℝ) :
    HasDerivAt (fun y : ℝ => v2362Mode (-1) (a*y^2+b*y+c))
      ((2*a*x+b) • (v2362Rate (-1) * v2362Mode (-1) (a*x^2+b*x+c))) x := by
  have hp : HasDerivAt (fun y : ℝ => a*y^2+b*y+c) (2*a*x+b) x := by
    have h1 := ((hasDerivAt_id x).pow 2).const_mul a
    have h2 := (hasDerivAt_id x).const_mul b
    convert (h1.add h2).add_const c using 1 <;> simp [id] <;> ring
  exact (v2362_mode_derivative (-1) (a*x^2+b*x+c)).scomp x hp

/-- Local quantitative bound for the first derivative of the phase.
The all-order bound for the periodized chart amplitude is still open. -/
theorem v2365_quadratic_phase_derivative_bound (a b c x A B R : ℝ)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hx : |x| ≤ R) :
    ‖(2*a*x+b) • (v2362Rate (-1) * v2362Mode (-1) (a*x^2+b*x+c))‖ ≤
      (2*A*R+B)*‖v2362Rate (-1)‖ := by
  have hA : 0 ≤ A := (abs_nonneg a).trans ha
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hprod : |a|*|x| ≤ A*R :=
    mul_le_mul ha hx (abs_nonneg x) hA
  have hsum : |2*a*x+b| ≤ 2*A*R+B := by
    calc
      _ ≤ |2*a*x| + |b| := abs_add_le _ _
      _ = 2*(|a|*|x|)+|b| := by rw [abs_mul, abs_mul]; norm_num <;> ring
      _ ≤ _ := by linarith
  rw [norm_smul, Real.norm_eq_abs, norm_mul, v2362_mode_phase, v115_phase_norm, mul_one]
  exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)

end OpenAI086

namespace OpenAI086
open scoped BigOperators

/-- Quantitative cutoff for a torus Fourier series whose omitted modes
are enumerated by shells beginning at K. This composes actual Fourier
reconstruction with the shell summation bound. The chart-specific
partition and coefficient decay are explicit premises. -/
theorem v2364_torus_dyadic_cutoff {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖))
    (s : Finset (d → ℤ)) {S : ℕ → Type*} [∀ n, Fintype (S n)]
    (e : (Σ n, S n) ≃ {n : d → ℤ // n ∉ s})
    (M r : ℝ) (K : ℕ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (hs : ∀ n, ∑ j : S n, ‖UnitAddTorus.mFourierCoeff f (e ⟨n,j⟩).1‖ ≤ M*r^(K+n)) :
    ‖f - ∑ n ∈ s, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n‖ ≤ 2*M*r^K := by
  have hb := v2364_shell_partition_summable e
    (fun n : {n : d → ℤ // n ∉ s} => UnitAddTorus.mFourierCoeff f n.1)
    (M*r^K) r (mul_nonneg hM (pow_nonneg hr _)) hr hr2
    (fun n => by simpa only [pow_add, mul_assoc] using hs n)
  calc
    _ ≤ ∑' n : {n : d → ℤ // n ∉ s}, ‖UnitAddTorus.mFourierCoeff f n.1‖ :=
      v2364_torus_truncation f h s
    _ ≤ 2*(M*r^K) := hb.2
    _ = 2*M*r^K := by ring

end OpenAI086

namespace OpenAI086
open scoped BigOperators

/-- Max-coordinate lattice radius, including the zero-dimensional lattice.
The extra one assigns the zero mode to shell zero. -/
def v2367Radius {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  1 + Finset.univ.sup (fun j => (v j).natAbs)

def v2367ShellIndex {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  (v2367Radius v).log2

abbrev V2367Shell (d n : ℕ) := {v : Fin d → ℤ // v2367ShellIndex v = n}

theorem v2367_shell_bounds {d n : ℕ} (v : V2367Shell d n) :
    2^n ≤ v2367Radius v.1 ∧ v2367Radius v.1 < 2^(n+1) := by
  have hp : v2367Radius v.1 ≠ 0 := by unfold v2367Radius; omega
  have hl := Nat.log2_self_le hp
  have hu := Nat.lt_log2_self (n := v2367Radius v.1)
  have he : (v2367Radius v.1).log2 = n := v.property
  exact ⟨by simpa only [he] using hl, by simpa only [he] using hu⟩

/-- Every coordinate lies in a finite integer box, with no restriction on
which lattice points are considered in the complete infinite partition. -/
theorem v2367_coordinate_bound {d n : ℕ} (v : V2367Shell d n) (j : Fin d) :
    (v.1 j).natAbs < 2^(n+1) := by
  have h : (v.1 j).natAbs ≤ Finset.univ.sup (fun i : Fin d => (v.1 i).natAbs) :=
    Finset.le_sup (f := fun i : Fin d => (v.1 i).natAbs) (Finset.mem_univ j)
  have hu := (v2367_shell_bounds v).2
  unfold v2367Radius at hu
  omega

/-- A concrete finite box encoding. The sign is retained, so positive and
negative frequencies cannot be accidentally identified. -/
def v2367Encode {d n : ℕ} (v : V2367Shell d n) : Fin d → Fin (2*2^(n+1)+1) :=
  fun j => ⟨(v.1 j + (2^(n+1) : ℕ)).toNat, by
    have h := v2367_coordinate_bound v j
    have h' : |v.1 j| < (2^(n+1) : ℕ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h
    have hh := abs_lt.mp h'
    have ht := Int.toNat_of_nonneg (show 0 ≤ v.1 j + (2^(n+1) : ℕ) by omega)
    omega⟩

theorem v2367_encode_injective (d n : ℕ) : Function.Injective (@v2367Encode d n) := by
  intro u v h
  apply Subtype.ext
  funext j
  have h' := congrArg (fun f => (f j).val) h
  have hu := v2367_coordinate_bound u j
  have hv := v2367_coordinate_bound v j
  have hu' : |u.1 j| < (2^(n+1) : ℕ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hu
  have hv' : |v.1 j| < (2^(n+1) : ℕ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hv
  have h1 := (abs_lt.mp hu').1
  have h2 := (abs_lt.mp hv').1
  have hu0 := Int.toNat_of_nonneg (show 0 ≤ u.1 j + (2^(n+1) : ℕ) by omega)
  have hv0 := Int.toNat_of_nonneg (show 0 ≤ v.1 j + (2^(n+1) : ℕ) by omega)
  change (u.1 j + (2^(n+1) : ℕ)).toNat = (v.1 j + (2^(n+1) : ℕ)).toNat at h'
  omega

noncomputable instance v2367ShellFintype (d n : ℕ) : Fintype (V2367Shell d n) :=
  Fintype.ofInjective v2367Encode (v2367_encode_injective d n)

/-- A box count with the correct dimension exponent. -/
theorem v2367_shell_card (d n : ℕ) :
    Fintype.card (V2367Shell d n) ≤ (2*2^(n+1)+1)^d := by
  simpa [Fintype.card_fun] using
    (Fintype.card_le_of_injective v2367Encode (v2367_encode_injective d n))

/-- An actual equivalence of the complete integer lattice, not an assumed
shell enumeration or an approximation by a finite box. -/
def v2367ShellEquiv (d : ℕ) : (Σ n, V2367Shell d n) ≃ (Fin d → ℤ) :=
  Equiv.sigmaFiberEquiv (@v2367ShellIndex d)

/-- The V236.4 summability argument no longer assumes an external shell
partition. Only coefficient decay on these concrete shells is required. -/
theorem v2367_lattice_summable (d : ℕ) (a : (Fin d → ℤ) → ℂ)
    (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (h : ∀ n, ∑ j : V2367Shell d n, ‖a j.1‖ ≤ M*r^n) :
    Summable (fun j => ‖a j‖) ∧ (∑' j, ‖a j‖) ≤ 2*M := by
  apply v2364_shell_partition_summable (v2367ShellEquiv d) a M r hM hr hr2
  intro n
  exact h n

/-- Actual Fourier reconstruction on the torus from concrete lattice-shell
bounds, without a separately assumed global summability statement. -/
theorem v2367_torus_from_shells (d : ℕ) (f : C(UnitAddTorus (Fin d), ℂ))
    (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr2 : r ≤ 1/2)
    (h : ∀ n, ∑ j : V2367Shell d n, ‖UnitAddTorus.mFourierCoeff f j.1‖ ≤ M*r^n) :
    HasSum (fun j : Fin d → ℤ => UnitAddTorus.mFourierCoeff f j • UnitAddTorus.mFourier j) f := by
  exact v2364_torus_reconstruction f
    (v2367_lattice_summable d (UnitAddTorus.mFourierCoeff f) M r hM hr hr2 h).1

end OpenAI086

namespace OpenAI086

/-- Derivative recurrence for a function whose logarithmic derivative is
an affine function L with constant derivative mu. This is a genuine
function-valued jet, not merely a numerical sequence. -/
noncomputable def v2368Jet (f L : ℝ → ℂ) (mu : ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | 1 => fun x => L x * f x
  | n+2 => fun x => L x * v2368Jet f L mu (n+1) x +
      ((n+1 : ℕ) : ℂ) * mu * v2368Jet f L mu n x

/-- Prove the recurrence is the actual successive derivative chain, by
simultaneous induction on two consecutive derivatives. -/
theorem v2368_jet_derivative (f L : ℝ → ℂ) (mu : ℂ) (x : ℝ)
    (hf : HasDerivAt f (L x*f x) x) (hL : HasDerivAt L mu x) (n : ℕ) :
    HasDerivAt (v2368Jet f L mu n) (v2368Jet f L mu (n+1) x) x := by
  have hp : ∀ k : ℕ,
      HasDerivAt (v2368Jet f L mu k) (v2368Jet f L mu (k+1) x) x ∧
      HasDerivAt (v2368Jet f L mu (k+1)) (v2368Jet f L mu (k+2) x) x := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa [v2368Jet] using hf, ?_⟩
      convert hL.mul hf using 1 <;> simp [v2368Jet] <;> ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have ha := hL.mul ih.2
      have hb := ih.1.const_mul (((k+1 : ℕ) : ℂ)*mu)
      have hc := ha.add hb
      change HasDerivAt
        (fun y => L y * v2368Jet f L mu (k+1) y +
          ((k+1 : ℕ) : ℂ)*mu*v2368Jet f L mu k y)
        (L x*v2368Jet f L mu (k+2) x +
          ((k+2 : ℕ) : ℂ)*mu*v2368Jet f L mu (k+1) x) x
      convert hc using 1 <;> push_cast <;> ring
  exact (hp n).1

/-- Pointwise all-order bound for the actual jet. The factorial absorbs
both terms of the affine logarithmic-derivative recurrence. -/
theorem v2368_jet_bound (f L : ℝ → ℂ) (mu : ℂ) (x B : ℝ)
    (hB : 0 ≤ B) (hf : ‖f x‖ ≤ 1) (hL : ‖L x‖ ≤ B)
    (hmu : ‖mu‖ ≤ B^2) (n : ℕ) :
    ‖v2368Jet f L mu n x‖ ≤ (n.factorial:ℝ)*B^n := by
  have hp : ∀ k : ℕ,
      ‖v2368Jet f L mu k x‖ ≤ (k.factorial:ℝ)*B^k ∧
      ‖v2368Jet f L mu (k+1) x‖ ≤ ((k+1).factorial:ℝ)*B^(k+1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa [v2368Jet] using hf, ?_⟩
      simpa [v2368Jet, norm_mul] using
        (mul_le_mul hL hf (norm_nonneg _) hB)
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change ‖L x*v2368Jet f L mu (k+1) x +
        ((k+1 : ℕ) : ℂ)*mu*v2368Jet f L mu k x‖ ≤
        ((k+2).factorial:ℝ)*B^(k+2)
      calc
        _ ≤ ‖L x‖*‖v2368Jet f L mu (k+1) x‖ +
            ((k+1:ℕ):ℝ)*‖mu‖*‖v2368Jet f L mu k x‖ := by
          simpa only [norm_mul, Complex.norm_natCast] using
            (norm_add_le (L x*v2368Jet f L mu (k+1) x)
              (((k+1:ℕ):ℂ)*mu*v2368Jet f L mu k x))
        _ ≤ B*(((k+1).factorial:ℝ)*B^(k+1)) +
            ((k+1:ℕ):ℝ)*B^2*((k.factorial:ℝ)*B^k) := by
          apply add_le_add
          · exact mul_le_mul hL ih.2 (norm_nonneg _) hB
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hmu (by positivity))
              ih.1 (norm_nonneg _) (by positivity)
        _ ≤ ((k+2).factorial:ℝ)*B^(k+2) := by
          have hpos : 0 ≤ ((k+1).factorial:ℝ)*B^(k+2) := by positivity
          have he : B*(((k+1).factorial:ℝ)*B^(k+1)) +
              ((k+1:ℕ):ℝ)*B^2*((k.factorial:ℝ)*B^k) =
              2*(((k+1).factorial:ℝ)*B^(k+2)) := by
            simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
              pow_succ] <;> ring
          have hk : (2:ℝ) ≤ ((k+2:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ k+2 by omega)
          calc
            _ = 2*(((k+1).factorial:ℝ)*B^(k+2)) := he
            _ ≤ ((k+2:ℕ):ℝ)*(((k+1).factorial:ℝ)*B^(k+2)) :=
              mul_le_mul_of_nonneg_right hk hpos
            _ = ((k+2).factorial:ℝ)*B^(k+2) := by
              rw [Nat.factorial_succ (k+1), Nat.cast_mul]
              ring
  exact (hp n).1

/-- Specialize the actual recurrence to the quadratic phase used in the
chart. Both initial differential identities are proved, not assumed. -/
noncomputable def v2368QuadraticJet (a b c : ℝ) : ℕ → ℝ → ℂ :=
  v2368Jet (fun x => v2362Mode (-1) (a*x^2+b*x+c))
    (fun x => (2*a*x+b) • v2362Rate (-1)) ((2*a) • v2362Rate (-1))

theorem v2368_quadratic_jet_derivative (a b c x : ℝ) (n : ℕ) :
    HasDerivAt (v2368QuadraticJet a b c n)
      (v2368QuadraticJet a b c (n+1) x) x := by
  unfold v2368QuadraticJet
  apply v2368_jet_derivative
  · simpa [smul_mul_assoc] using v2365_quadratic_phase_derivative a b c x
  · have h := ((hasDerivAt_id x).const_mul (2*a)).add_const b
    have h' := h.smul_const (v2362Rate (-1))
    simpa [id] using h'

/-- Uniform bound on each actual coordinate derivative of a quadratic
phase on a bounded coordinate set, with the two rate bounds exposed. -/
theorem v2368_quadratic_jet_bound (a b c x B : ℝ) (n : ℕ)
    (hB : 0 ≤ B) (hL : |2*a*x+b|*‖v2362Rate (-1)‖ ≤ B)
    (hmu : |2*a|*‖v2362Rate (-1)‖ ≤ B^2) :
    ‖v2368QuadraticJet a b c n x‖ ≤ (n.factorial:ℝ)*B^n := by
  unfold v2368QuadraticJet
  apply v2368_jet_bound _ _ _ _ _ hB
  · rw [v2362_mode_phase, v115_phase_norm]
  · simpa [norm_smul, Real.norm_eq_abs] using hL
  · simpa [norm_smul, Real.norm_eq_abs] using hmu

end OpenAI086

namespace OpenAI086
open scoped BigOperators

/-- Concrete shell count and coefficient decay imply the shell mass bound.
This closes the lattice-point counting premise in V236; the actual
chart-specific derivative/IBP estimate is still a separate premise. -/
theorem v2367_concrete_shell_decay (d n q : ℕ) (a : (Fin d → ℤ) → ℂ)
    (D : ℝ) (hD : 0 ≤ D)
    (hcoeff : ∀ v : V2367Shell d n, ‖a v.1‖ ≤ D/((2:ℝ)^n)^(d+q)) :
    ∑ v : V2367Shell d n, ‖a v.1‖ ≤ (5:ℝ)^d*D/((2:ℝ)^n)^q := by
  classical
  have hT : (1:ℝ) ≤ 2^n := by
    first | exact one_le_pow₀ (by norm_num) | exact one_le_pow₀ (by norm_num) _
  have hbox : (2:ℝ)*2^(n+1)+1 ≤ 5*2^n := by
    rw [pow_succ]
    linarith
  have hnat := v2367_shell_card d n
  have hc : (Fintype.card (V2367Shell d n):ℝ) ≤ ((2:ℝ)*2^(n+1)+1)^d := by
    exact_mod_cast hnat
  have hcount : (Fintype.card (V2367Shell d n):ℝ) ≤ (5:ℝ)^d*((2:ℝ)^n)^d := by
    rw [← mul_pow]
    exact hc.trans (pow_le_pow_left₀ (by positivity) hbox _)
  apply v236_shell_decay Finset.univ (fun v : V2367Shell d n => a v.1)
    D ((5:ℝ)^d) ((2:ℝ)^n) d q hD (by positivity) hT
  · simpa using hcount
  · exact fun v _ => hcoeff v

/-- Uniform reconstruction from concrete inverse-power decay, with one
power beyond the dimension already sufficient for absolute convergence. -/
theorem v2367_torus_from_pointwise_decay (d : ℕ)
    (f : C(UnitAddTorus (Fin d), ℂ)) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ n (v : V2367Shell d n),
      ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ D/((2:ℝ)^n)^(d+1)) :
    HasSum (fun j : Fin d → ℤ => UnitAddTorus.mFourierCoeff f j • UnitAddTorus.mFourier j) f := by
  apply v2367_torus_from_shells d f ((5:ℝ)^d*D) (1/2) (by positivity)
    (by norm_num) (by norm_num)
  intro n
  have hs := v2367_concrete_shell_decay d n 1 (UnitAddTorus.mFourierCoeff f) D hD (h n)
  simpa only [pow_one, div_eq_mul_inv, ← inv_pow, show (2:ℝ)⁻¹ = 1/2 by norm_num] using hs

end OpenAI086

namespace OpenAI086
open scoped BigOperators
open MeasureTheory

/-- Identify the analytic quadratic jet with Mathlib's actual iterated
one-dimensional derivative. This connects V236.8 to Leibniz estimates. -/
theorem v23681_quadratic_iterated (a b c : ℝ) (n : ℕ) :
    iteratedDeriv n (v2368QuadraticJet a b c 0) = v2368QuadraticJet a b c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (v2368_quadratic_jet_derivative a b c x n).deriv

/-- Coordinate-wise Leibniz estimate for complex-valued cutoff/phase
products. The finite-horizon base A can depend on the Gevrey order N.
This uses the real-domain, complex-algebra iterated derivative theorem. -/
theorem v23681_product_horizon (f g : ℝ → ℂ) (N k : ℕ) (hk : k ≤ N)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (A M K : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (x : ℝ)
    (bf : ∀ i ≤ N, ‖iteratedDeriv i f x‖ ≤ M*A^i)
    (bg : ∀ i ≤ N, ‖iteratedDeriv i g x‖ ≤ K*A^i) :
    ‖iteratedDeriv k (fun y => f y*g y) x‖ ≤ M*K*((k:ℝ)+1)*(2*A)^k := by
  rw [iteratedDeriv_fun_mul (hf k).contDiffAt (hg k).contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),
        ‖(k.choose i:ℂ)*iteratedDeriv i f x*iteratedDeriv (k-i) g x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (k+1), M*K*(2*A)^k := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have hchoose : (k.choose i:ℝ) ≤ (2:ℝ)^k := by
        exact_mod_cast Nat.choose_le_two_pow k i
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (2:ℝ)^k*(M*A^i)*(K*A^(k-i)) := by
          exact mul_le_mul (mul_le_mul hchoose (bf i (hik.trans hk))
            (norm_nonneg _) (by positivity)) (bg (k-i) (by omega))
            (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_pow]
          have he : A^i*A^(k-i) = A^k := by rw [← pow_add, Nat.add_sub_of_le hik]
          calc
            _ = M*K*(2:ℝ)^k*(A^i*A^(k-i)) := by ring
            _ = _ := by rw [he]; ring
    _ = _ := by simp [Finset.sum_const]; ring

/-- The previous jet estimate is a bound on actual iterated derivatives,
not just on a recursively specified sequence. -/
theorem v23681_quadratic_iterated_bound (a b c x B : ℝ) (n : ℕ)
    (hB : 0 ≤ B) (hL : |2*a*x+b|*‖v2362Rate (-1)‖ ≤ B)
    (hmu : |2*a|*‖v2362Rate (-1)‖ ≤ B^2) :
    ‖iteratedDeriv n (v2368QuadraticJet a b c 0) x‖ ≤ (n.factorial:ℝ)*B^n := by
  rw [v23681_quadratic_iterated]
  exact v2368_quadratic_jet_bound a b c x B n hB hL hmu

/-- An actual product-measure Fourier integral with one real coordinate
and the remaining coordinates in an arbitrary measured parameter space.
Integrability is required on the product, rather than assuming Fubini. -/
theorem v23682_fubini_coefficient {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (F : X → ℝ → ℂ) (w : X → ℂ) (k : ℤ)
    (hi : Integrable (fun z : X × ℝ => (F z.1 z.2 * v2362Mode k z.2)*w z.1)
      (μ.prod (volume.restrict (Set.Ioc (0:ℝ) 1)))) :
    (∫ z : X × ℝ, (F z.1 z.2 * v2362Mode k z.2)*w z.1
      ∂(μ.prod (volume.restrict (Set.Ioc (0:ℝ) 1)))) =
    ∫ x, v2362Coeff (F x) k * w x ∂μ := by
  rw [integral_prod _ hi]
  congr 1
  funext x
  rw [integral_mul_const]
  unfold v2362Coeff
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

/-- Actual coordinate IBP followed by integration in all remaining
parameters. This does not yet identify the product measure with the
Haar measure on UnitAddTorus in the manuscript's chart coordinates. -/
theorem v23682_product_fourier_decay {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : ℕ → X → ℝ → ℂ)
    (w : X → ℂ) (k : ℤ) (m : ℕ) (M : ℝ) (hk : k ≠ 0)
    (hw : ∀ x, ‖w x‖ = 1)
    (hd : ∀ p x t, t ∈ Set.uIcc (0:ℝ) 1 →
      HasDerivAt (F p x) (F (p+1) x t) t)
    (hi : ∀ p x, IntervalIntegrable (F (p+1) x) volume 0 1)
    (hp : ∀ p x, F p x 1 = F p x 0)
    (hM : ∀ x t, t ∈ Set.uIoc (0:ℝ) 1 → ‖F m x t‖ ≤ M)
    (hprod : Integrable (fun z : X × ℝ => (F 0 z.1 z.2*v2362Mode k z.2)*w z.1)
      (μ.prod (volume.restrict (Set.Ioc (0:ℝ) 1)))) :
    ‖∫ z : X × ℝ, (F 0 z.1 z.2*v2362Mode k z.2)*w z.1
      ∂(μ.prod (volume.restrict (Set.Ioc (0:ℝ) 1)))‖ ≤ M/‖v2362Rate k‖^m := by
  rw [v23682_fubini_coefficient μ (F 0) w k hprod]
  have h : ∀ x, ‖v2362Coeff (F 0 x) k * w x‖ ≤ M/‖v2362Rate k‖^m := by
    intro x
    rw [norm_mul, hw x, mul_one]
    exact v2362_fourier_decay_sup (fun p => F p x) k m M
      (fun p t ht => hd p x t ht) (fun p => hi p x) (fun p => hp p x) hk (hM x)
  have hb := MeasureTheory.norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall h : ∀ᵐ x ∂μ,
      ‖v2362Coeff (F 0 x) k * w x‖ ≤ M/‖v2362Rate k‖^m)
  simpa using hb

/-- Positive shells contain a coordinate at least half their lower
radius. The maximum-coordinate choice is constructed, not assumed. -/
theorem v23682_large_coordinate {d n : ℕ} (v : V2367Shell d (n+1)) :
    ∃ j : Fin d, 2^n ≤ (v.1 j).natAbs := by
  classical
  by_contra! h
  have hsup : Finset.univ.sup (fun j : Fin d => (v.1 j).natAbs) ≤ 2^n-1 := by
    apply Finset.sup_le
    intro j _
    have hj := h j
    omega
  have hl := (v2367_shell_bounds v).1
  unfold v2367Radius at hl
  rw [pow_succ] at hl
  have hp : 0 < (2:ℕ)^n := by positivity
  omega

end OpenAI086

namespace OpenAI086

/-- Reconstruction follows from decay in every nonzero coordinate of the
actual torus coefficient. The largest-coordinate shell choice is now
internal. The coordinate-decay hypothesis must still be obtained by
identifying the torus Haar integral with the preceding slice integral. -/
theorem v23682_torus_from_coordinate_decay (d : ℕ)
    (f : C(UnitAddTorus (Fin d), ℂ)) (M0 M : ℝ)
    (hM0 : 0 ≤ M0) (hM : 0 ≤ M)
    (h0 : ∀ v : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M0)
    (h : ∀ (v : Fin d → ℤ) (j : Fin d), 0 < (v j).natAbs →
      ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M/((v j).natAbs:ℝ)^(d+1)) :
    HasSum (fun j : Fin d → ℤ => UnitAddTorus.mFourierCoeff f j • UnitAddTorus.mFourier j) f := by
  let D : ℝ := M0 + M*2^(d+1)
  apply v2367_torus_from_pointwise_decay d f D (by dsimp [D]; positivity)
  intro n v
  cases n with
  | zero =>
    simp only [pow_zero, one_pow, div_one]
    apply (h0 v.1).trans
    dsimp [D]
    have hp : 0 ≤ M*2^(d+1) := by positivity
    linarith
  | succ n =>
    obtain ⟨j, hj⟩ := v23682_large_coordinate v
    have hp : 0 < (2:ℕ)^n := by positivity
    have hv : 0 < (v.1 j).natAbs := hp.trans_le hj
    have hj' : (2:ℝ)^n ≤ ((v.1 j).natAbs:ℝ) := by exact_mod_cast hj
    have hpow : ((2:ℝ)^n)^(d+1) ≤ ((v.1 j).natAbs:ℝ)^(d+1) :=
      pow_le_pow_left₀ (by positivity) hj' _
    calc
      _ ≤ M/((v.1 j).natAbs:ℝ)^(d+1) := h v.1 j hv
      _ ≤ M/((2:ℝ)^n)^(d+1) := div_le_div_of_nonneg_left hM (by positivity) hpow
      _ = (M*2^(d+1))/((2:ℝ)^(n+1))^(d+1) := by
        rw [pow_succ (2:ℝ) n, mul_pow]
        field_simp <;> ring
      _ ≤ D/((2:ℝ)^(n+1))^(d+1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [D]
        linarith

end OpenAI086

namespace OpenAI086
open scoped BigOperators
open MeasureTheory

/-! V236.9: actual Haar coefficients, coordinate Fubini and reconstruction.
The smooth-periodization derivative estimates remain explicit obligations.
These declarations are candidates until checked against the pinned Mathlib. -/

/-- The coordinate integration interval is the actual unit-period Haar
fundamental cube; no equality of Fourier coefficients is assumed. -/
theorem v2369_cube_coeff (d : ℕ) (f : C(UnitAddTorus (Fin d), ℂ))
    (v : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f v =
      ∫ x : Fin d → ℝ in {x | ∀ j, x j ∈ Set.Ioc (0:ℝ) 1},
        f (fun j => (x j : UnitAddCircle)) * ∏ j, v2362Mode (v j) (x j) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral f v (fun _ => 0)]
  simp only [zero_add]
  apply integral_congr_ae
  filter_upwards with x
  rw [v2364_torus_real_lift (-v) x, smul_eq_mul, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [v2362_mode_phase]
  simp

/-- Identify the actual unit-circle monomial with the earlier negative
Fourier mode on the real covering space. -/
theorem v2369_circle_mode (k : ℤ) (x : ℝ) :
    AddCircle.fourier (-k) (x : UnitAddCircle) = v2362Mode k x := by
  rw [AddCircle.fourier_coe_apply]
  unfold v2362Mode v2362Rate
  congr 1
  push_cast
  ring

/-- Split a genuine torus character at any selected coordinate. -/
theorem v2369_character_split (d : ℕ) (j : Fin (d+1))
    (v : Fin (d+1) → ℤ) (a : UnitAddCircle) (z : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (-v) (j.insertNth a z) =
      AddCircle.fourier (-(v j)) a *
        UnitAddTorus.mFourier (fun i => -(v (j.succAbove i))) z := by
  change (∏ i, AddCircle.fourier ((-v) i) (j.insertNth a z i)) = _
  rw [Fin.prod_univ_succAbove _ j]
  simp [UnitAddTorus.mFourier]

/-- Disintegrate a torus coefficient into actual Haar integrals on the
remaining coordinates and the selected unit interval. Fubini is invoked
on a compact torus; the integrability premise is stated explicitly. -/
theorem v2369_torus_slice (d : ℕ) (j : Fin (d+1))
    (f : C(UnitAddTorus (Fin (d+1)), ℂ)) (v : Fin (d+1) → ℤ)
    (hi : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin d) =>
      UnitAddTorus.mFourier (-v) (j.insertNth p.1 p.2) * f (j.insertNth p.1 p.2))) :
    UnitAddTorus.mFourierCoeff f v =
      ∫ z : UnitAddTorus (Fin d),
        v2362Coeff (fun x => f (j.insertNth (x : UnitAddCircle) z)) (v j) *
          UnitAddTorus.mFourier (fun i => -(v (j.succAbove i))) z := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => UnitAddCircle) j
  let g : UnitAddTorus (Fin (d+1)) → ℂ := fun x => UnitAddTorus.mFourier (-v) x * f x
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove _ j
  have hcomp := (MeasurePreserving.symm e hm).integral_comp e.symm.measurableEmbedding g
  have he : ∀ p : UnitAddCircle × UnitAddTorus (Fin d), e.symm p = j.insertNth p.1 p.2 := by
    intro p
    rfl
  have hchange : UnitAddTorus.mFourierCoeff f v =
      ∫ p : UnitAddCircle × UnitAddTorus (Fin d),
        UnitAddTorus.mFourier (-v) (j.insertNth p.1 p.2) * f (j.insertNth p.1 p.2) := by
    unfold UnitAddTorus.mFourierCoeff
    simp only [smul_eq_mul]
    simpa only [g, Function.comp_def, he] using hcomp.symm
  rw [hchange, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with z
  let w := UnitAddTorus.mFourier (fun i => -(v (j.succAbove i))) z
  have hfun : (fun a : UnitAddCircle => UnitAddTorus.mFourier (-v) (j.insertNth a z) *
      f (j.insertNth a z)) =
      (fun a : UnitAddCircle => (AddCircle.fourier (-(v j)) a * f (j.insertNth a z))*w) := by
    funext a
    rw [v2369_character_split]
    dsimp [w]
    ring
  rw [hfun, integral_mul_const]
  congr 1
  unfold v2362Coeff
  have hc := AddCircle.fourierCoeff_eq_intervalIntegral
    (fun a : UnitAddCircle => f (j.insertNth a z)) (v j) 0
  unfold AddCircle.fourierCoeff at hc
  change (∫ a : UnitAddCircle, AddCircle.fourier (-(v j)) a • f (j.insertNth a z)
    ∂AddCircle.haarAddCircle) = _ at hc
  simpa [smul_eq_mul, v2369_circle_mode, mul_comm] using hc

/-- Compute the Fourier rate exactly and remove the frequency-denominator
comparison from the reconstruction interface. -/
theorem v2369_rate_norm (k : ℤ) :
    ‖v2362Rate k‖ = 2 * Real.pi * (k.natAbs : ℝ) := by
  rw [v2362Rate, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg Real.pi_pos.le]
  rw [Int.cast_natAbs]

/-- Uniform coefficient bound on the actual probability torus. -/
theorem v2369_coeff_sup (d : ℕ) (f : C(UnitAddTorus (Fin d), ℂ))
    (v : Fin d → ℤ) (M : ℝ) (hf : ∀ x, ‖f x‖ ≤ M) :
    ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M := by
  unfold UnitAddTorus.mFourierCoeff
  apply MeasureTheory.norm_integral_le_of_norm_le_const
  filter_upwards with x
  rw [norm_smul]
  have hnorm : ‖UnitAddTorus.mFourier (-v) x‖ ≤ 1 := by
    simpa only [UnitAddTorus.mFourier_norm] using
      ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-v)) x
  calc
    _ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ M := by simpa using hf x

/-- Actual coordinate Fourier decay: no assumed coefficient-decay or
assumed equality of the torus and slice integrals. Only derivative chain
and integrability obligations remain. -/
theorem v2369_torus_coordinate_decay (d : ℕ) (j : Fin (d+1))
    (f : C(UnitAddTorus (Fin (d+1)), ℂ)) (v : Fin (d+1) → ℤ)
    (F : ℕ → UnitAddTorus (Fin d) → ℝ → ℂ) (m : ℕ) (M : ℝ)
    (hk : v j ≠ 0) (hM0 : 0 ≤ M)
    (hbase : ∀ z x, F 0 z x = f (j.insertNth (x : UnitAddCircle) z))
    (hd : ∀ p z t, t ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (F p z) (F (p+1) z t) t)
    (hi : ∀ p z, IntervalIntegrable (F (p+1) z) volume 0 1)
    (hp : ∀ p z, F p z 1 = F p z 0)
    (hM : ∀ z t, t ∈ Set.uIoc (0:ℝ) 1 → ‖F m z t‖ ≤ M)
    (hprod : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin d) =>
      UnitAddTorus.mFourier (-v) (j.insertNth p.1 p.2) * f (j.insertNth p.1 p.2))) :
    ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M / ((v j).natAbs:ℝ)^m := by
  rw [v2369_torus_slice d j f v hprod]
  have hbound : ∀ z : UnitAddTorus (Fin d),
      ‖v2362Coeff (fun x => f (j.insertNth (x : UnitAddCircle) z)) (v j) *
        UnitAddTorus.mFourier (fun i => -(v (j.succAbove i))) z‖ ≤ M/‖v2362Rate (v j)‖^m := by
    intro z
    rw [norm_mul]
    have hw : ‖UnitAddTorus.mFourier (fun i => -(v (j.succAbove i))) z‖ ≤ 1 := by
      simpa only [UnitAddTorus.mFourier_norm] using ContinuousMap.norm_coe_le_norm
        (UnitAddTorus.mFourier (fun i => -(v (j.succAbove i)))) z
    have hb := v2362_fourier_decay_sup (fun p => F p z) (v j) m M
      (fun p t ht => hd p z t ht) (fun p => hi p z) (fun p => hp p z) hk (hM z)
    simp only [hbase] at hb
    calc
      _ ≤ ‖v2362Coeff (fun x => f (j.insertNth (x : UnitAddCircle) z)) (v j)‖ * 1 :=
        mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ ≤ _ := by simpa using hb
  have hh := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (UnitAddTorus (Fin d))))
    (Filter.Eventually.of_forall hbound)
  apply hh.trans
  rw [v2369_rate_norm]
  have hpos : (0:ℝ) < (v j).natAbs := by
    exact_mod_cast (Int.natAbs_pos.mpr hk)
  have hrate : (↑(v j).natAbs : ℝ) ≤ 2 * Real.pi * (v j).natAbs := by
    have hpi : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi hpos.le
  exact div_le_div_of_nonneg_left hM0 (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hrate _)

end OpenAI086

namespace OpenAI086
open scoped BigOperators
open MeasureTheory

/-- Sharpen the V236.8.1 product derivative estimate by summing the
binomial coefficients exactly, rather than bounding them one by one. -/
theorem v23691_product_horizon (f g : ℝ → ℂ) (N k : ℕ) (hk : k ≤ N)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (A M K : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (x : ℝ)
    (bf : ∀ i ≤ N, ‖iteratedDeriv i f x‖ ≤ M*A^i)
    (bg : ∀ i ≤ N, ‖iteratedDeriv i g x‖ ≤ K*A^i) :
    ‖iteratedDeriv k (fun y => f y*g y) x‖ ≤ M*K*(2*A)^k := by
  rw [iteratedDeriv_fun_mul (hf k).contDiffAt (hg k).contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1),
        ‖(k.choose i:ℂ)*iteratedDeriv i f x*iteratedDeriv (k-i) g x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*(M*K*A^k) := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (k.choose i:ℝ)*(M*A^i)*(K*A^(k-i)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (bf i (hik.trans hk)) (by positivity))
            (bg (k-i) (by omega)) (norm_nonneg _) (by positivity)
        _ = _ := by
          have he : A^i*A^(k-i) = A^k := by rw [← pow_add, Nat.add_sub_of_le hik]
          calc
            _ = (k.choose i:ℝ)*(M*K*(A^i*A^(k-i))) := by ring
            _ = _ := by rw [he]
    _ = _ := by
      rw [← Finset.sum_mul, mul_pow]
      have hc : (∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)) = (2:ℝ)^k := by
        exact_mod_cast Nat.sum_range_choose k
      rw [hc]
      ring

/-- The product Haar integrability used in V236.9 is automatic for a
continuous torus amplitude: transfer integrability through the actual
measure-preserving coordinate equivalence. -/
theorem v23691_slice_integrable (d : ℕ) (j : Fin (d+1))
    (f : C(UnitAddTorus (Fin (d+1)), ℂ)) (v : Fin (d+1) → ℤ) :
    Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin d) =>
      UnitAddTorus.mFourier (-v) (j.insertNth p.1 p.2) * f (j.insertNth p.1 p.2)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => UnitAddCircle) j
  let g : UnitAddTorus (Fin (d+1)) → ℂ := fun x => UnitAddTorus.mFourier (-v) x * f x
  have hg : Continuous g := (UnitAddTorus.mFourier (-v)).continuous.mul f.continuous
  have hi : Integrable g := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hm : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ j
  have ht := ((MeasurePreserving.symm e hm).integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  change Integrable (g ∘ e.symm) at ht
  exact ht

/-- Quantitative reconstruction of a continuous torus amplitude from
actual coordinate derivative chains. No coefficient bound, Fubini
identity or product-integrability premise is required. The construction
and uniform Gevrey bounds of the chains for the chart remain open. -/
theorem v23691_reconstruction_from_chains (d : ℕ)
    (f : C(UnitAddTorus (Fin (d+1)), ℂ))
    (F : Fin (d+1) → ℕ → UnitAddTorus (Fin d) → ℝ → ℂ)
    (M0 M : ℝ) (hM0 : 0 ≤ M0) (hM : 0 ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ M0)
    (hbase : ∀ j z x, F j 0 z x = f (j.insertNth (x : UnitAddCircle) z))
    (hd : ∀ j p z t, t ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (F j p z) (F j (p+1) z t) t)
    (hi : ∀ j p z, IntervalIntegrable (F j (p+1) z) volume 0 1)
    (hp : ∀ j p z, F j p z 1 = F j p z 0)
    (hb : ∀ j z t, t ∈ Set.uIoc (0:ℝ) 1 → ‖F j (d+2) z t‖ ≤ M) :
    HasSum (fun v : Fin (d+1) → ℤ => UnitAddTorus.mFourierCoeff f v • UnitAddTorus.mFourier v) f := by
  apply v23682_torus_from_coordinate_decay (d+1) f M0 M hM0 hM
  · intro v
    exact v2369_coeff_sup (d+1) f v M0 hf
  · intro v j hv
    have hk : v j ≠ 0 := by
      intro h
      simp [h] at hv
    exact v2369_torus_coordinate_decay d j f v (F j) (d+2) M hk hM
      (hbase j) (hd j) (hi j) (hp j) (hb j) (v23691_slice_integrable d j f v)

end OpenAI086

namespace OpenAI086
open scoped BigOperators
open MeasureTheory

/-- All derivatives of a differentiable periodic chain are periodic.
This discharges endpoint matching in integration by parts from a single
period identity, whenever the actual global derivative chain exists. -/
theorem v23692_periodic_chain (F : ℕ → ℝ → ℂ)
    (h0 : Function.Periodic (F 0) 1)
    (hd : ∀ n x, HasDerivAt (F n) (F (n+1) x) x) :
    ∀ n, Function.Periodic (F n) 1 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro x
    have hshift := (hd n (x+1)).comp x ((hasDerivAt_id x).add_const 1)
    have he : (fun t : ℝ => F n (t+1)) = F n := funext ih
    have hs : HasDerivAt (F n) (F (n+1) (x+1)) x := by
      simpa [Function.comp_def, he] using hshift
    exact hs.unique (hd n x)

/-- A general decay exponent, rather than only dimension plus one.
The upper shell bound is uniform in every actual coefficient satisfying
the derived coordinate estimate. This is the shell mechanism on p.20. -/
theorem v23692_shell_decay (d q n : ℕ) (f : C(UnitAddTorus (Fin d), ℂ))
    (M0 M : ℝ) (hM0 : 0 ≤ M0) (hM : 0 ≤ M)
    (h0 : ∀ v : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M0)
    (h : ∀ (v : Fin d → ℤ) (j : Fin d), 0 < (v j).natAbs →
      ‖UnitAddTorus.mFourierCoeff f v‖ ≤ M/((v j).natAbs:ℝ)^(d+q)) :
    ∑ v : V2367Shell d n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤
      (5:ℝ)^d*(M0+M*2^(d+q))/((2:ℝ)^n)^q := by
  let D : ℝ := M0+M*2^(d+q)
  apply v2367_concrete_shell_decay d n q (UnitAddTorus.mFourierCoeff f) D (by dsimp [D]; positivity)
  intro v
  cases n with
  | zero =>
    simp only [pow_zero, one_pow, div_one]
    apply (h0 v.1).trans
    dsimp [D]
    have hp : 0 ≤ M*2^(d+q) := by positivity
    linarith
  | succ n =>
    obtain ⟨j, hj⟩ := v23682_large_coordinate v
    have hv : 0 < (v.1 j).natAbs := (by positivity : 0 < (2:ℕ)^n).trans_le hj
    have hj' : (2:ℝ)^n ≤ ((v.1 j).natAbs:ℝ) := by exact_mod_cast hj
    have hpow : ((2:ℝ)^n)^(d+q) ≤ ((v.1 j).natAbs:ℝ)^(d+q) :=
      pow_le_pow_left₀ (by positivity) hj' _
    calc
      _ ≤ M/((v.1 j).natAbs:ℝ)^(d+q) := h v.1 j hv
      _ ≤ M/((2:ℝ)^n)^(d+q) := div_le_div_of_nonneg_left hM (by positivity) hpow
      _ = (M*2^(d+q))/((2:ℝ)^(n+1))^(d+q) := by
        rw [pow_succ (2:ℝ) n, mul_pow]
        field_simp <;> ring
      _ ≤ D/((2:ℝ)^(n+1))^(d+q) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [D]
        linarith

/-- Actual torus shell masses with an arbitrary prescribed inverse-power
saving. The order of the coordinate derivative is dimension + q, so
choosing q=J(d_paper+1)^2 produces the needed positive tail exponent
once the chart-specific Gevrey envelope is established. -/
theorem v23692_shells_from_chains (d q n : ℕ)
    (f : C(UnitAddTorus (Fin (d+1)), ℂ))
    (F : Fin (d+1) → ℕ → UnitAddTorus (Fin d) → ℝ → ℂ)
    (M0 M : ℝ) (hM0 : 0 ≤ M0) (hM : 0 ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ M0)
    (hbase : ∀ j z x, F j 0 z x = f (j.insertNth (x : UnitAddCircle) z))
    (hd : ∀ j p z t, t ∈ Set.uIcc (0:ℝ) 1 → HasDerivAt (F j p z) (F j (p+1) z t) t)
    (hi : ∀ j p z, IntervalIntegrable (F j (p+1) z) volume 0 1)
    (hp : ∀ j p z, F j p z 1 = F j p z 0)
    (hb : ∀ j z t, t ∈ Set.uIoc (0:ℝ) 1 → ‖F j (d+1+q) z t‖ ≤ M) :
    ∑ v : V2367Shell (d+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤
      (5:ℝ)^(d+1)*(M0+M*2^(d+1+q))/((2:ℝ)^n)^q := by
  apply v23692_shell_decay (d+1) q n f M0 M hM0 hM
  · intro v
    exact v2369_coeff_sup (d+1) f v M0 hf
  · intro v j hv
    have hk : v j ≠ 0 := by
      intro h
      simp [h] at hv
    exact v2369_torus_coordinate_decay d j f v (F j) (d+1+q) M hk hM
      (hbase j) (hd j) (hi j) (hp j) (hb j) (v23691_slice_integrable d j f v)

end OpenAI086

namespace OpenAI086
open scoped BigOperators
open MeasureTheory Filter Topology

/-! V236.10: differentiate the actual residue periodization along real
coordinate paths. A single finite box works in a whole neighborhood.
No global termwise differentiation of an uncontrolled infinite series
is used. The smooth summand derivative chain is an explicit premise. -/

/-- Derivatives of a smooth chain vanish wherever the original function
vanishes on an open set. This includes derivatives at all orders. -/
theorem v23610_chain_zero_open (G : ℕ → ℝ → ℂ) (O : Set ℝ)
    (hO : IsOpen O) (hz : ∀ x ∈ O, G 0 x = 0)
    (hd : ∀ p x, HasDerivAt (G p) (G (p+1) x) x) :
    ∀ p x, x ∈ O → G p x = 0 := by
  intro p
  induction p with
  | zero => exact hz
  | succ p ih =>
    intro x hx
    have he : G p =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact ih y hy
    have hconst : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 x := by
      simpa using (hasDerivAt_const x (0 : ℂ))
    exact (hd p x).unique (hconst.congr_of_eventuallyEq he)

/-- Coordinate support is inherited by every term derivative along a
continuous path, without assuming that support separately at each order. -/
theorem v23610_chain_support {d : ℕ} (P : ℤ) (a : Fin d → ℤ)
    (u : ℝ → Fin d → ℝ) (R : ℝ) (G : ℕ → (Fin d → ℤ) → ℝ → ℂ)
    (hu : ∀ i, Continuous (fun x => u x i))
    (h0 : ∀ n x, G 0 n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R)
    (hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x) :
    ∀ p n x, G p n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R := by
  intro p n x hn i
  by_contra h
  let O : Set ℝ := {y | R < |u y i-((a i+P*n i:ℤ):ℝ)|}
  have hO : IsOpen O := isOpen_lt continuous_const ((hu i).sub continuous_const).abs
  have hx : x ∈ O := lt_of_not_ge h
  have hz : ∀ y ∈ O, G 0 n y = 0 := by
    intro y hy
    by_contra hy0
    exact (not_lt_of_ge (h0 n y hy0 i)) hy
  exact hn (v23610_chain_zero_open (fun k => G k n) O hO hz (fun k y => hd k n y) p x hx)

/-- Index-space box for the residue class a+P Z^d. The radius decreases
by P, rather than growing with the size of the horizontal frequency. -/
noncomputable def v23610ResidueBox {d : ℕ} (P : ℤ) (a : Fin d → ℤ)
    (u : Fin d → ℝ) (R : ℝ) : Finset (Fin d → ℤ) :=
  v116LatticeBox (fun i => (u i-(a i:ℝ))/(P:ℝ)) (R/(P:ℝ))

theorem v23610_mem_residue_box {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : Fin d → ℝ) (R : ℝ) (n : Fin d → ℤ) :
    n ∈ v23610ResidueBox P a u R ↔ ∀ i, |u i-((a i+P*n i:ℤ):ℝ)| ≤ R := by
  have hp : (0:ℝ) < (P:ℝ) := by exact_mod_cast hP
  unfold v23610ResidueBox
  rw [v116_mem_lattice_box]
  constructor <;> intro h i
  · have hi := h i
    have he : (u i-(a i:ℝ))/(P:ℝ)-(n i:ℝ) =
        (u i-((a i+P*n i:ℤ):ℝ))/(P:ℝ) := by
      push_cast
      field_simp [hp.ne'] <;> ring
    rw [he, abs_div, abs_of_pos hp] at hi
    exact (div_le_div_iff_of_pos_right hp).mp hi
  · have he : (u i-(a i:ℝ))/(P:ℝ)-(n i:ℝ) =
        (u i-((a i+P*n i:ℤ):ℝ))/(P:ℝ) := by
      push_cast
      field_simp [hp.ne'] <;> ring
    rw [he, abs_div, abs_of_pos hp]
    exact (div_le_div_iff_of_pos_right hp).mpr (h i)

theorem v23610_residue_card {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : Fin d → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ((v23610ResidueBox P a u R).card:ℝ) ≤ (2*(R/(P:ℝ))+1)^d := by
  have hp : (0:ℝ) < (P:ℝ) := by exact_mod_cast hP
  exact v116_lattice_box_card _ _ (div_nonneg hR hp.le)

/-- A fixed finite sum represents a chain at all nearby points. -/
theorem v23610_local_residue_sum {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : ℝ → Fin d → ℝ) (R L : ℝ) (hL : 0 ≤ L)
    (G : ℕ → (Fin d → ℤ) → ℝ → ℂ) (p : ℕ) (x y : ℝ)
    (hs : ∀ n t, G p n t ≠ 0 → ∀ i, |u t i-((a i+P*n i:ℤ):ℝ)| ≤ R)
    (hLip : ∀ t t' i, |u t i-u t' i| ≤ L*|t-t'|)
    (hxy : |y-x| ≤ 1) :
    (∑' n, G p n y) = ∑ n ∈ v23610ResidueBox P a (u x) (R+L), G p n y := by
  classical
  apply tsum_eq_sum
  intro n hn
  by_contra hz
  apply hn
  apply (v23610_mem_residue_box P hP a (u x) (R+L) n).mpr
  intro i
  have hstep : |u x i-u y i| ≤ L := by
    calc
      _ = |u y i-u x i| := abs_sub_comm _ _
      _ ≤ L*|y-x| := hLip y x i
      _ ≤ L*1 := mul_le_mul_of_nonneg_left hxy hL
      _ = L := mul_one _
  have ht := abs_add_le (u x i-u y i) (u y i-((a i+P*n i:ℤ):ℝ))
  rw [show u x i-u y i+(u y i-((a i+P*n i:ℤ):ℝ)) =
    u x i-((a i+P*n i:ℤ):ℝ) by ring] at ht
  linarith [hs n y hz i]

/-- Actual termwise differentiation of the infinite residue series by
local finite agreement and Mathlib's finite-sum derivative theorem. -/
theorem v23610_residue_derivative {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : ℝ → Fin d → ℝ) (R L : ℝ) (hL : 0 ≤ L)
    (G : ℕ → (Fin d → ℤ) → ℝ → ℂ)
    (hu : ∀ i, Continuous (fun x => u x i))
    (hs : ∀ n x, G 0 n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R)
    (hLip : ∀ t t' i, |u t i-u t' i| ≤ L*|t-t'|)
    (hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x) (p : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∑' n, G p n y) (∑' n, G (p+1) n x) x := by
  classical
  let S := v23610ResidueBox P a (u x) (R+L)
  have hall := v23610_chain_support P a u R G hu hs hd
  have he : (fun y => ∑' n, G p n y) =ᶠ[𝓝 x] (fun y => ∑ n ∈ S, G p n y) := by
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨1, by norm_num, ?_⟩
    intro y hy
    have hy' : |y-x| ≤ 1 := by
      rw [Real.dist_eq] at hy
      exact hy.le
    exact v23610_local_residue_sum P hP a u R L hL G p x y (hall p) hLip hy'
  have hsum : HasDerivAt (fun y => ∑ n ∈ S, G p n y) (∑ n ∈ S, G (p+1) n x) x :=
    HasDerivAt.fun_sum (fun n _ => hd p n x)
  have hvalue : (∑' n, G (p+1) n x) = ∑ n ∈ S, G (p+1) n x :=
    v23610_local_residue_sum P hP a u R L hL G (p+1) x x (hall (p+1)) hLip (by simp)
  rw [hvalue]
  exact hsum.congr_of_eventuallyEq he

/-- Connect the actual periodized amplitude at order zero to its entire
coordinate derivative chain. Continuity/integrability of every derivative
follows from the next-order derivative, not from a separate premise. -/
theorem v23610_periodized_chain {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (s u : ℝ → Fin d → ℝ) (R L : ℝ) (hL : 0 ≤ L)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (G : ℕ → (Fin d → ℤ) → ℝ → ℂ)
    (hbase : ∀ n x, G 0 n x = F (s x) (fun i => u x i-((a i+P*n i:ℤ):ℝ)))
    (hs : ∀ z w, F z w ≠ 0 → ∀ i, |w i| ≤ R)
    (hu : ∀ i, Continuous (fun x => u x i))
    (hLip : ∀ t t' i, |u t i-u t' i| ≤ L*|t-t'|)
    (hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x) :
    let A : ℕ → ℝ → ℂ := fun p x => ∑' n, G p n x
    (∀ x, A 0 x = v2361Periodization P a F (s x) (u x)) ∧
    (∀ p x, HasDerivAt (A p) (A (p+1) x) x) ∧
    (∀ p, Continuous (A p)) ∧
    (∀ p, IntervalIntegrable (A p) volume 0 1) := by
  dsimp only
  have hs0 : ∀ n x, G 0 n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R := by
    intro n x hn
    rw [hbase] at hn
    exact hs _ _ hn
  have hder := v23610_residue_derivative P hP a u R L hL G hu hs0 hLip hd
  have hc : ∀ p, Continuous (fun x => ∑' n, G p n x) :=
    fun p => continuous_iff_continuousAt.mpr (fun x => (hder p x).continuousAt)
  refine ⟨?_, hder, hc, ?_⟩
  · intro x
    unfold v2361Periodization
    exact tsum_congr (fun n => hbase n x)
  · intro p
    exact (hc p).intervalIntegrable 0 1

/-! V236.11: quantitative summand-to-periodization and pooling budgets.
The explicit finite-horizon derivative envelope for the complete chart
cutoff/phase product is still needed. -/

/-- Uniform derivative budget of a residue periodization. The count
uses the box at the actual point, not the larger differentiation box. -/
theorem v23611_residue_bound {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : Fin d → ℝ) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (g : (Fin d → ℤ) → ℂ)
    (hs : ∀ n, g n ≠ 0 → ∀ i, |u i-((a i+P*n i:ℤ):ℝ)| ≤ R)
    (hb : ∀ n, ‖g n‖ ≤ M) :
    ‖∑' n, g n‖ ≤ (2*(R/(P:ℝ))+1)^d*M := by
  classical
  have he : (∑' n, g n) = ∑ n ∈ v23610ResidueBox P a u R, g n := by
    apply tsum_eq_sum
    intro n hn
    by_contra hz
    exact hn ((v23610_mem_residue_box P hP a u R n).mpr (hs n hz))
  rw [he]
  calc
    _ ≤ ∑ n ∈ v23610ResidueBox P a u R, ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ v23610ResidueBox P a u R, M := Finset.sum_le_sum (fun n _ => hb n)
    _ = ((v23610ResidueBox P a u R).card:ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (v23610_residue_card P hP a u R hR) hM

/-- Transfer termwise derivative bounds to the actual periodized chain,
including the zero-dimensional case. -/
theorem v23611_chain_bound {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (u : ℝ → Fin d → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (G : ℕ → (Fin d → ℤ) → ℝ → ℂ) (B : ℕ → ℝ)
    (hu : ∀ i, Continuous (fun x => u x i))
    (hs : ∀ n x, G 0 n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R)
    (hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x)
    (hB : ∀ p, 0 ≤ B p) (hb : ∀ p n x, ‖G p n x‖ ≤ B p) :
    ∀ p x, ‖∑' n, G p n x‖ ≤ (2*(R/(P:ℝ))+1)^d*B p := by
  intro p x
  exact v23611_residue_bound P hP a (u x) R (B p) hR (hB p) (fun n => G p n x)
    (fun n hn => v23610_chain_support P a u R G hu hs hd p n x hn) (fun n => hb p n x)

/-- Pool nonnegative coefficient envelopes across frequency collisions.
Unlike a bound on the norm of a pooled complex coefficient, this bounds
its sum of absolute envelopes, as required by Lemma 4.4. -/
theorem v23611_pool_collisions {I J : Type*} [Fintype I] [Fintype J]
    (key : I → J) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∑ j : J, ∑ i : I, (if key i = j then b i else 0) = ∑ i : I, b i := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [eq_comm]

/-- A pooled shell envelope can pay for any finite number of projection,
residue and slow-lattice choices. No cancellation is used. -/
theorem v23611_pool_shells {I J : Type*} [Fintype I] [Fintype J]
    (b : I → J → ℝ) (D T : ℝ) (q : ℕ)
    (h : ∀ i, ∑ j, b i j ≤ D/T^q) :
    ∑ j, ∑ i, b i j ≤ (Fintype.card I:ℝ)*D/T^q := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : I, D/T^q := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [nsmul_eq_mul] <;> ring

end OpenAI086

#print axioms OpenAI086.v23610_chain_zero_open
#print axioms OpenAI086.v23610_chain_support
#print axioms OpenAI086.v23610_mem_residue_box
#print axioms OpenAI086.v23610_residue_card
#print axioms OpenAI086.v23610_local_residue_sum
#print axioms OpenAI086.v23610_residue_derivative
#print axioms OpenAI086.v23610_periodized_chain
#print axioms OpenAI086.v23611_residue_bound
#print axioms OpenAI086.v23611_chain_bound
#print axioms OpenAI086.v23611_pool_collisions
#print axioms OpenAI086.v23611_pool_shells

namespace OpenAI086
open scoped BigOperators
open MeasureTheory

/-- The exact bounded amplitude inside the residue periodization on
p.19: the original cutoff, slow-coordinate cutoff, equality selector,
symmetric quadratic term and slow-skew phase. -/
noncomputable def v23610ChartAmplitude {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (s w : Fin d → ℝ) : ℂ :=
  η s * χ w * E (fun i => s i - (∑ j, Ps i j*w j) - N i) *
    v115Phase ((∑ i, ∑ j, w i*Cs i j*w j)/2 + ∑ i, ∑ j, s i*Ca i j*w j)

theorem v23610_chart_support {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (R : ℝ)
    (hs : ∀ w, χ w ≠ 0 → ∀ i, |w i| ≤ R) :
    ∀ s w, v23610ChartAmplitude Cs Ca Ps N χ η E s w ≠ 0 → ∀ i, |w i| ≤ R := by
  intro s w h
  apply hs w
  intro hz
  exact h (by simp [v23610ChartAmplitude, hz])

/-- Construct the actual summand chain from ordinary smoothness, rather
than requiring the existence of an arbitrary derivative chain. -/
theorem v23610_smooth_chain {I : Type*} (g : I → ℝ → ℂ)
    (hg : ∀ i (n : ℕ), ContDiff ℝ n (g i)) :
    ∀ p i x, HasDerivAt (iteratedDeriv p (g i)) (iteratedDeriv (p+1) (g i) x) x := by
  intro p i x
  have hh := (contDiff_nat_iff_iteratedDeriv.mp (hg i (p+1))).2 p (by omega)
  rw [iteratedDeriv_succ]
  exact (hh x).hasDerivAt

/-- All iterated coordinate derivatives of the actual residue sum are
sums of the true iterated derivatives of its individual smooth terms. -/
theorem v23610_iterated_periodization {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (s u : ℝ → Fin d → ℝ) (R L : ℝ) (hL : 0 ≤ L)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hs : ∀ z w, F z w ≠ 0 → ∀ i, |w i| ≤ R)
    (hu : ∀ i, Continuous (fun x => u x i))
    (hLip : ∀ t t' i, |u t i-u t' i| ≤ L*|t-t'|)
    (hg : ∀ (n : Fin d → ℤ) (k : ℕ), ContDiff ℝ k
      (fun x => F (s x) (fun i => u x i-((a i+P*n i:ℤ):ℝ)))) :
    ∀ p, iteratedDeriv p (fun x => v2361Periodization P a F (s x) (u x)) =
      fun x => ∑' n : Fin d → ℤ, iteratedDeriv p
        (fun y => F (s y) (fun i => u y i-((a i+P*n i:ℤ):ℝ))) x := by
  let g := fun (n : Fin d → ℤ) (x : ℝ) => F (s x) (fun i => u x i-((a i+P*n i:ℤ):ℝ))
  let G := fun (p : ℕ) (n : Fin d → ℤ) => iteratedDeriv p (g n)
  have hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x := v23610_smooth_chain g hg
  have hbase : ∀ n x, G 0 n x = F (s x) (fun i => u x i-((a i+P*n i:ℤ):ℝ)) := by
    intro n x
    simp [G,g]
  have hchain := v23610_periodized_chain P hP a s u R L hL F G hbase hs hu hLip hd
  intro p
  induction p with
  | zero =>
    simp only [iteratedDeriv_zero]
    funext x
    exact (hchain.1 x).symm
  | succ p ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hchain.2.1 p x).deriv

end OpenAI086

#print axioms OpenAI086.v23610_chart_support
#print axioms OpenAI086.v23610_smooth_chain
#print axioms OpenAI086.v23610_iterated_periodization

namespace OpenAI086
open MeasureTheory

/-- Integrated coordinate Fourier bound on the actual residue-periodized
amplitude. Periodicity of the order-zero path suffices; all derivative
endpoint identities and interval integrability follow from the chain.
The bound B is for individual term derivatives, not Fourier coefficients. -/
theorem v23611_periodized_fourier_decay {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (s u : ℝ → Fin d → ℝ) (R L : ℝ)
    (hR : 0 ≤ R) (hL : 0 ≤ L)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (G : ℕ → (Fin d → ℤ) → ℝ → ℂ) (B : ℕ → ℝ) (k : ℤ) (m : ℕ)
    (hk : k ≠ 0)
    (hbase : ∀ n x, G 0 n x = F (s x) (fun i => u x i-((a i+P*n i:ℤ):ℝ)))
    (hs : ∀ z w, F z w ≠ 0 → ∀ i, |w i| ≤ R)
    (hu : ∀ i, Continuous (fun x => u x i))
    (hLip : ∀ t t' i, |u t i-u t' i| ≤ L*|t-t'|)
    (hd : ∀ p n x, HasDerivAt (G p n) (G (p+1) n x) x)
    (hperiod : Function.Periodic (fun x => v2361Periodization P a F (s x) (u x)) 1)
    (hB : ∀ p, 0 ≤ B p) (hb : ∀ p n x, ‖G p n x‖ ≤ B p) :
    ‖v2362Coeff (fun x => v2361Periodization P a F (s x) (u x)) k‖ ≤
      ((2*(R/(P:ℝ))+1)^d*B m)/‖v2362Rate k‖^m := by
  let A := fun (p : ℕ) (x : ℝ) => ∑' n, G p n x
  have hc := v23610_periodized_chain P hP a s u R L hL F G hbase hs hu hLip hd
  have hzero : A 0 = fun x => v2361Periodization P a F (s x) (u x) := funext hc.1
  have hp0 : Function.Periodic (A 0) 1 := by rw [hzero]; exact hperiod
  have hp := v23692_periodic_chain A hp0 hc.2.1
  have hs0 : ∀ n x, G 0 n x ≠ 0 → ∀ i, |u x i-((a i+P*n i:ℤ):ℝ)| ≤ R := by
    intro n x hn
    rw [hbase] at hn
    exact hs _ _ hn
  have hbound := v23611_chain_bound P hP a u R hR G B hu hs0 hd hB hb
  have h := v2362_fourier_decay_sup A k m ((2*(R/(P:ℝ))+1)^d*B m)
    (fun p x _ => hc.2.1 p x) (fun p => hc.2.2.2 (p+1))
    (fun p => by simpa using hp p 0) hk (fun x _ => hbound m x)
  rw [hzero] at h
  exact h

end OpenAI086

#print axioms OpenAI086.v23611_periodized_fourier_decay

namespace OpenAI086
open scoped BigOperators
open Filter Topology MeasureTheory

/-! V236.12: slow extension and concrete four-factor chart estimates.
The derivative estimates are finite-horizon and keep the individual
pulled-back cutoff bounds explicit. -/

/-- Four factors, with the same finite-horizon derivative rate. The
balanced product avoids a superfluous polynomial loss in derivative order. -/
theorem v23612_four_product (f g h l : ℝ → ℂ) (N k : ℕ) (hk : k ≤ N)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (hh : ∀ n : ℕ, ContDiff ℝ n h) (hl : ∀ n : ℕ, ContDiff ℝ n l)
    (A M K U W : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (x : ℝ)
    (bf : ∀ i ≤ N, ‖iteratedDeriv i f x‖ ≤ M*A^i)
    (bg : ∀ i ≤ N, ‖iteratedDeriv i g x‖ ≤ K*A^i)
    (bh : ∀ i ≤ N, ‖iteratedDeriv i h x‖ ≤ U*A^i)
    (bl : ∀ i ≤ N, ‖iteratedDeriv i l x‖ ≤ W*A^i) :
    ‖iteratedDeriv k (fun y => f y*g y*h y*l y) x‖ ≤ M*K*U*W*(4*A)^k := by
  have bfg : ∀ i ≤ N, ‖iteratedDeriv i (fun y => f y*g y) x‖ ≤ (M*K)*(2*A)^i :=
    fun i hi => v23691_product_horizon f g N i hi hf hg A M K hA hM hK x bf bg
  have bhl : ∀ i ≤ N, ‖iteratedDeriv i (fun y => h y*l y) x‖ ≤ (U*W)*(2*A)^i :=
    fun i hi => v23691_product_horizon h l N i hi hh hl A U W hA hU hW x bh bl
  have H := v23691_product_horizon (fun y => f y*g y) (fun y => h y*l y) N k hk
    (fun n => (hf n).mul (hg n)) (fun n => (hh n).mul (hl n))
    (2*A) (M*K) (U*W) (by positivity) (mul_nonneg hM hK) (mul_nonneg hU hW) x bfg bhl
  simpa only [mul_assoc, show (2:ℝ)*(2*A)=4*A by ring] using H

/-- A finite derivative horizon absorbs the quadratic factorial in the
rate, with no dependence on the constant phase coefficient. -/
theorem v23612_quadratic_horizon (a b c x B : ℝ) (N k : ℕ) (hk : k ≤ N)
    (hB : 0 ≤ B) (hL : |2*a*x+b|*‖v2362Rate (-1)‖ ≤ B)
    (hmu : |2*a|*‖v2362Rate (-1)‖ ≤ B^2) :
    ‖iteratedDeriv k (v2368QuadraticJet a b c 0) x‖ ≤ (((N+1:ℕ):ℝ)*B)^k := by
  have hfac : ∀ i ≤ N, i.factorial ≤ (N+1)^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [Nat.factorial_succ, pow_succ]
      calc
        (i+1)*i.factorial ≤ (N+1)*(N+1)^i := Nat.mul_le_mul (by omega) (ih (by omega))
        _ = _ := Nat.mul_comm _ _
  have hfac' : (k.factorial:ℝ) ≤ ((N+1:ℕ):ℝ)^k := by exact_mod_cast hfac k hk
  calc
    _ ≤ (k.factorial:ℝ)*B^k := v23681_quadratic_iterated_bound a b c x B k hB hL hmu
    _ ≤ ((N+1:ℕ):ℝ)^k*B^k := mul_le_mul_of_nonneg_right hfac' (pow_nonneg hB k)
    _ = _ := by rw [mul_pow]

/-- Apply the four-factor estimate to the actual chart expression.  The
three pulled-back cutoffs and the phase have individual derivative bounds;
the chain-rule estimates for the cutoffs are a separate obligation. -/
theorem v23612_chart_horizon {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N0 : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (s w : ℝ → Fin d → ℝ)
    (N k : ℕ) (hk : k ≤ N) (A M K U W x : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    let f := fun y => η (s y)
    let g := fun y => χ (w y)
    let h := fun y => E (fun i => s y i - (∑ j, Ps i j*w y j) - N0 i)
    let l := fun y => v115Phase ((∑ i, ∑ j, w y i*Cs i j*w y j)/2 + ∑ i, ∑ j, s y i*Ca i j*w y j)
    (∀ n : ℕ, ContDiff ℝ n f) → (∀ n : ℕ, ContDiff ℝ n g) →
    (∀ n : ℕ, ContDiff ℝ n h) → (∀ n : ℕ, ContDiff ℝ n l) →
    (∀ i ≤ N, ‖iteratedDeriv i f x‖ ≤ M*A^i) →
    (∀ i ≤ N, ‖iteratedDeriv i g x‖ ≤ K*A^i) →
    (∀ i ≤ N, ‖iteratedDeriv i h x‖ ≤ U*A^i) →
    (∀ i ≤ N, ‖iteratedDeriv i l x‖ ≤ W*A^i) →
    ‖iteratedDeriv k (fun y => v23610ChartAmplitude Cs Ca Ps N0 χ η E (s y) (w y)) x‖ ≤ M*K*U*W*(4*A)^k := by
  dsimp only
  intro hf hg hh hl bf bg bh bl
  unfold v23610ChartAmplitude
  exact v23612_four_product _ _ _ _ N k hk hf hg hh hl A M K U W hA hM hK hU hW x bf bg bh bl

/-- Slow periodization by a second residue sum. The inner horizontal
period remains P0, and the outer slow period is P1. -/
noncomputable def v23612DoublePeriodization {d : ℕ} (P0 P1 : ℤ) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) : ℂ :=
  v2361Periodization P1 0 (fun u' s' => v2361Periodization P0 a F s' u') u s

theorem v23612_slow_period {d : ℕ} (P0 P1 : ℤ) (a m : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) :
    v23612DoublePeriodization P0 P1 a F (fun i => s i+(P1:ℝ)*(m i:ℝ)) u =
      v23612DoublePeriodization P0 P1 a F s u := by
  unfold v23612DoublePeriodization
  exact v2361_periodic_shift P1 0 m (fun u' s' => v2361Periodization P0 a F s' u') u s

theorem v23612_horizontal_period {d : ℕ} (P0 P1 : ℤ) (a m : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) :
    v23612DoublePeriodization P0 P1 a F s (fun i => u i+(P0:ℝ)*(m i:ℝ)) =
      v23612DoublePeriodization P0 P1 a F s u := by
  unfold v23612DoublePeriodization
  change (∑' n : Fin d → ℤ, v2361Periodization P0 a F
      (fun i => s i-((0+P1*n i:ℤ):ℝ)) (fun i => u i+(P0:ℝ)*(m i:ℝ))) =
    ∑' n : Fin d → ℤ, v2361Periodization P0 a F (fun i => s i-((0+P1*n i:ℤ):ℝ)) u
  apply tsum_congr
  intro n
  exact v2361_periodic_shift P0 a m F _ u

/-- On the central support box the new slow periodization is exactly the
original residue sum. The strict width assumption prevents aliasing. -/
theorem v23612_slow_agreement {d : ℕ} (P0 P1 : ℤ) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (s u : Fin d → ℝ) (R : ℝ)
    (hP : 2*R < (P1:ℝ)) (hR : 0 ≤ R)
    (hs : ∀ i, |s i| ≤ R)
    (hF : ∀ s' w, F s' w ≠ 0 → ∀ i, |s' i| ≤ R) :
    v23612DoublePeriodization P0 P1 a F s u = v2361Periodization P0 a F s u := by
  classical
  let G := fun (m : Fin d → ℤ) => v2361Periodization P0 a F
    (fun i => s i-((0+P1*m i:ℤ):ℝ)) u
  change (∑' m, G m) = _
  have hG : ∀ m : Fin d → ℤ, m ≠ 0 → G m = 0 := by
    intro m hm
    have he : ∃ i, m i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hm (funext h)
    obtain ⟨i, hi⟩ := he
    have hp : 0 < (P1:ℝ) := by linarith
    have ha := v20_nonzero_integer_abs_cast (m i) hi
    have hl : (P1:ℝ) ≤ |(P1:ℝ)*(m i:ℝ)| := by
      rw [abs_mul, abs_of_pos hp]
      simpa using mul_le_mul_of_nonneg_left ha hp.le
    unfold G v2361Periodization
    have hz : ∀ n : Fin d → ℤ, F (fun j => s j-((0+P1*m j:ℤ):ℝ))
        (fun j => u j-((a j+P0*n j:ℤ):ℝ)) = 0 := by
      intro n
      by_contra hn
      have hb := hF _ _ hn i
      push_cast at hb
      have ht := v24_abs_sub_le (s i) (s i-(P1:ℝ)*(m i:ℝ))
      rw [show s i-(s i-(P1:ℝ)*(m i:ℝ)) = (P1:ℝ)*(m i:ℝ) by ring] at ht
      have hb' : |s i-(P1:ℝ)*(m i:ℝ)| ≤ R := by simpa using hb
      linarith [hs i]
    simp only [hz, tsum_zero]
  rw [tsum_eq_single 0 hG]
  simp [G]

end OpenAI086

namespace OpenAI086
open scoped BigOperators
open Filter Topology MeasureTheory

/-- Joint continuity of the residue sum.  This uses a local fixed finite
box for arbitrary continuous paths, not just continuity in each variable
separately. -/
theorem v23612_continuous_periodization {d : ℕ} {X : Type*} [TopologicalSpace X]
    (P : ℤ) (hP : 0 < P) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hF : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F p.1 p.2))
    (s u : X → Fin d → ℝ) (hs : Continuous s) (hu : Continuous u)
    (R : ℝ) (hR : ∀ z w, F z w ≠ 0 → ∀ i, |w i| ≤ R) :
    Continuous (fun x => v2361Periodization P a F (s x) (u x)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  let S := v23610ResidueBox P a (u x) (R+1)
  let g := fun (n : Fin d → ℤ) (y : X) => F (s y) (fun i => u y i-((a i+P*n i:ℤ):ℝ))
  have hc : ∀ n, Continuous (g n) := by
    intro n
    exact hF.comp (hs.prodMk (continuous_pi (fun i => ((continuous_apply i).comp hu).sub continuous_const)))
  have hsmall : ∀ᶠ y in 𝓝 x, ∀ i, |u y i-u x i| < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    have h : ContinuousAt (fun y : X => |u y i-u x i|) x :=
      (((continuous_apply i).comp hu).sub continuous_const).abs.continuousAt
    exact h.eventually_lt (show ContinuousAt (fun _ : X => (1:ℝ)) x from continuousAt_const) (by simp)
  have he : (fun y => v2361Periodization P a F (s y) (u y)) =ᶠ[𝓝 x]
      (fun y => ∑ n ∈ S, g n y) := by
    filter_upwards [hsmall] with y hy
    unfold v2361Periodization
    apply tsum_eq_sum
    intro n hn
    by_contra hz
    apply hn
    apply (v23610_mem_residue_box P hP a (u x) (R+1) n).mpr
    intro i
    have hb := hR _ _ hz i
    have ht := abs_add_le (u x i-u y i) (u y i-((a i+P*n i:ℤ):ℝ))
    rw [show u x i-u y i+(u y i-((a i+P*n i:ℤ):ℝ)) =
      u x i-((a i+P*n i:ℤ):ℝ) by ring, abs_sub_comm (u x i) (u y i)] at ht
    linarith [hy i]
  exact (continuousAt_congr he).mpr (continuous_finsetSum S (fun n _ => hc n)).continuousAt

/-- Joint continuity of the two-period extension from compact coordinate
support of the original amplitude. -/
theorem v23612_double_continuous {d : ℕ} (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1)
    (a : Fin d → ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hF : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F p.1 p.2))
    (R0 R1 : ℝ)
    (hs : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R1)
    (hw : ∀ s w, F s w ≠ 0 → ∀ i, |w i| ≤ R0) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => v23612DoublePeriodization P0 P1 a F p.1 p.2) := by
  have hc := v23612_continuous_periodization P0 hP0 a F hF
    (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.2) (fun p => p.1) continuous_snd continuous_fst R0 hw
  have hsup : ∀ u s, v2361Periodization P0 a F s u ≠ 0 → ∀ i, |s i| ≤ R1 := by
    intro u s h i
    by_contra hi
    apply h
    unfold v2361Periodization
    have hz : ∀ n : Fin d → ℤ, F s (fun j => u j-((a j+P0*n j:ℤ):ℝ)) = 0 := by
      intro n
      by_contra hn
      exact hi (hs _ _ hn i)
    simp only [hz, tsum_zero]
  unfold v23612DoublePeriodization
  exact v23612_continuous_periodization P1 hP1 0 (fun u s => v2361Periodization P0 a F s u)
    hc (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.2) (fun p => p.1)
    continuous_snd continuous_fst R1 hsup

/-- Descent of a continuous lattice-periodic function to the actual
Mathlib unit torus, using the product open quotient map.  No assumed
continuous lift is needed. -/
theorem v23613_torus_descent {ι : Type*} [Fintype ι] (G : (ι → ℝ) → ℂ)
    (hG : Continuous G)
    (hp : ∀ x (m : ι → ℤ), G (fun i => x i+(m i:ℝ)) = G x) :
    ∃ f : C(UnitAddTorus ι, ℂ), ∀ x : ι → ℝ, f (fun i => (x i : UnitAddCircle)) = G x := by
  classical
  let q : (ι → ℝ) → UnitAddTorus ι := fun x i => (x i : UnitAddCircle)
  have hq : IsOpenQuotientMap q := by
    exact IsOpenQuotientMap.piMap (fun _ : ι =>
      (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1:ℝ))))
  have hfiber : ∀ x y, q x = q y → G x = G y := by
    intro x y hxy
    have hm : ∀ i, ∃ m : ℤ, x i = y i+(m:ℝ) := by
      intro i
      have he : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun hxy i
      have hmem : x i-y i ∈ AddSubgroup.zmultiples (1:ℝ) :=
        QuotientAddGroup.eq_iff_sub_mem.mp he
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      refine ⟨m, ?_⟩
      have hm' : (m:ℝ) = x i-y i := by simpa [zsmul_eq_mul] using hm
      linarith
    choose m hm using hm
    rw [show x = (fun i => y i+(m i:ℝ)) from funext hm]
    exact hp y m
  let r : UnitAddTorus ι → (ι → ℝ) := fun z => Classical.choose (hq.surjective z)
  have hr : ∀ z, q (r z) = z := fun z => Classical.choose_spec (hq.surjective z)
  let f : UnitAddTorus ι → ℂ := G ∘ r
  have he : ∀ x, f (q x) = G x := fun x => hfiber _ _ (hr (q x))
  have hc : Continuous f := by
    apply hq.isQuotientMap.continuous_iff.mpr
    rw [show f ∘ q = G from funext he]
    exact hG
  exact ⟨⟨f, hc⟩, he⟩

/-- The normalized two-period chart descends to a torus with exactly
2d coordinates, indexed by the disjoint union of the two Fin d sets. -/
theorem v23613_chart_torus {d : ℕ} (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1)
    (a : Fin d → ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hF : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F p.1 p.2))
    (R0 R1 : ℝ) (hs : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R1)
    (hw : ∀ s w, F s w ≠ 0 → ∀ i, |w i| ≤ R0) :
    ∃ f : C(UnitAddTorus (Fin d ⊕ Fin d), ℂ),
      ∀ x : (Fin d ⊕ Fin d) → ℝ, f (fun i => (x i : UnitAddCircle)) =
        v23612DoublePeriodization P0 P1 a F (fun i => (P1:ℝ)*x (Sum.inl i))
          (fun i => (P0:ℝ)*x (Sum.inr i)) := by
  let G := fun x : (Fin d ⊕ Fin d) → ℝ => v23612DoublePeriodization P0 P1 a F
    (fun i => (P1:ℝ)*x (Sum.inl i)) (fun i => (P0:ℝ)*x (Sum.inr i))
  apply v23613_torus_descent G
  · exact (v23612_double_continuous P0 P1 hP0 hP1 a F hF R0 R1 hs hw).comp
      ((continuous_pi (fun i => continuous_const.mul (continuous_apply (Sum.inl i)))).prodMk
        (continuous_pi (fun i => continuous_const.mul (continuous_apply (Sum.inr i)))))
  · intro x m
    dsimp [G]
    simp only [mul_add]
    rw [v23612_slow_period P0 P1 a (fun i => m (Sum.inl i)) F,
      v23612_horizontal_period P0 P1 a (fun i => m (Sum.inr i)) F]

/-- Actual Fourier coefficients reconstruct the original (not extended)
residue chart on the support box.  Summability is a separate analytic
obligation, to be proved by coordinate decay on the descended function. -/
theorem v23613_chart_reconstruct {d : ℕ} (P0 P1 : ℤ) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (R : ℝ) (hP : 2*R < (P1:ℝ)) (hR : 0 ≤ R)
    (hF : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R)
    (f : C(UnitAddTorus (Fin d ⊕ Fin d), ℂ))
    (hbase : ∀ x : (Fin d ⊕ Fin d) → ℝ, f (fun i => (x i : UnitAddCircle)) =
      v23612DoublePeriodization P0 P1 a F (fun i => (P1:ℝ)*x (Sum.inl i))
        (fun i => (P0:ℝ)*x (Sum.inr i)))
    (habs : Summable (fun v : (Fin d ⊕ Fin d) → ℤ => ‖UnitAddTorus.mFourierCoeff f v‖))
    (x : (Fin d ⊕ Fin d) → ℝ) (hs : ∀ i, |(P1:ℝ)*x (Sum.inl i)| ≤ R) :
    (∑' v : (Fin d ⊕ Fin d) → ℤ, UnitAddTorus.mFourierCoeff f v *
      ∏ j, v115Phase ((v j:ℝ)*x j)) =
      v2361Periodization P0 a F (fun i => (P1:ℝ)*x (Sum.inl i))
        (fun i => (P0:ℝ)*x (Sum.inr i)) := by
  calc
    _ = f (fun i => (x i : UnitAddCircle)) := by
      simpa only [v2364_torus_real_lift, smul_eq_mul] using
        v2364_torus_pointwise f habs (fun i => (x i : UnitAddCircle))
    _ = _ := by rw [hbase x, v23612_slow_agreement P0 P1 a F _ _ R hP hR hs hF]

end OpenAI086

#print axioms OpenAI086.v23612_four_product
#print axioms OpenAI086.v23612_quadratic_horizon
#print axioms OpenAI086.v23612_chart_horizon
#print axioms OpenAI086.v23612_slow_period
#print axioms OpenAI086.v23612_horizontal_period
#print axioms OpenAI086.v23612_slow_agreement
#print axioms OpenAI086.v23612_continuous_periodization
#print axioms OpenAI086.v23612_double_continuous
#print axioms OpenAI086.v23613_torus_descent
#print axioms OpenAI086.v23613_chart_torus
#print axioms OpenAI086.v23613_chart_reconstruct

namespace OpenAI086
open scoped BigOperators

/-- Continuity of the exact p.19 amplitude follows from continuity of
its three cutoffs and the polynomial phase. -/
theorem v23613_chart_amplitude_continuous {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (hχ : Continuous χ) (hη : Continuous η) (hE : Continuous E) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      v23610ChartAmplitude Cs Ca Ps N χ η E p.1 p.2) := by
  unfold v23610ChartAmplitude v115Phase
  fun_prop

/-- Concrete amplitude instantiation: both compact support hypotheses
are inherited from the corresponding cutoff, not extra assumptions on
its lattice sums. -/
theorem v23613_actual_chart_torus {d : ℕ} (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1)
    (a : Fin d → ℤ) (Cs Ca Ps : Fin d → Fin d → ℝ) (N : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (hχ : Continuous χ) (hη : Continuous η) (hE : Continuous E)
    (R0 R1 : ℝ) (hs : ∀ s, η s ≠ 0 → ∀ i, |s i| ≤ R1)
    (hw : ∀ w, χ w ≠ 0 → ∀ i, |w i| ≤ R0) :
    ∃ f : C(UnitAddTorus (Fin d ⊕ Fin d), ℂ),
      ∀ x : (Fin d ⊕ Fin d) → ℝ, f (fun i => (x i : UnitAddCircle)) =
        v23612DoublePeriodization P0 P1 a (v23610ChartAmplitude Cs Ca Ps N χ η E)
          (fun i => (P1:ℝ)*x (Sum.inl i)) (fun i => (P0:ℝ)*x (Sum.inr i)) := by
  apply v23613_chart_torus P0 P1 hP0 hP1 a _
    (v23613_chart_amplitude_continuous Cs Ca Ps N χ η E hχ hη hE) R0 R1
  · intro s w h
    apply hs s
    intro hz
    exact h (by simp [v23610ChartAmplitude, hz])
  · exact v23610_chart_support Cs Ca Ps N χ η E R0 hw

end OpenAI086

#print axioms OpenAI086.v23613_chart_amplitude_continuous
#print axioms OpenAI086.v23613_actual_chart_torus

namespace OpenAI086
open scoped BigOperators
open MeasureTheory Filter Topology

/-! V236.14: two-stage locally finite differentiation. The constants
are products of the slow and horizontal lattice counts. The actual
summand derivative budget is still an explicit analytic input. -/

/-- Horizontal periodization preserves the compact slow support. -/
theorem v23614_slow_support {d : ℕ} (P : ℤ) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ) (R : ℝ)
    (hs : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R) :
    ∀ s u, v2361Periodization P a F s u ≠ 0 → ∀ i, |s i| ≤ R := by
  intro s u h i
  by_contra hi
  apply h
  unfold v2361Periodization
  have hz : ∀ n : Fin d → ℤ, F s (fun j => u j-((a j+P*n j:ℤ):ℝ)) = 0 := by
    intro n
    by_contra hn
    exact hi (hs _ _ hn i)
  simp only [hz, tsum_zero]

/-- The actual double periodization has a global derivative chain.
Each differentiation is justified by the finite-box support theorem;
no interchange of uncontrolled infinite sums is used. -/
theorem v23614_double_chain {d : ℕ} (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1)
    (a : Fin d → ℤ) (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (s u : ℝ → Fin d → ℝ) (R0 R1 L0 L1 : ℝ)
    (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1)
    (hs : ∀ z w, F z w ≠ 0 → ∀ i, |z i| ≤ R1)
    (hw : ∀ z w, F z w ≠ 0 → ∀ i, |w i| ≤ R0)
    (hcS : ∀ i, Continuous (fun x => s x i))
    (hcU : ∀ i, Continuous (fun x => u x i))
    (hLipS : ∀ t t' i, |s t i-s t' i| ≤ L1*|t-t'|)
    (hLipU : ∀ t t' i, |u t i-u t' i| ≤ L0*|t-t'|)
    (G : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ → ℂ) (B : ℕ → ℝ)
    (hbase : ∀ m n x, G 0 m n x = F (fun i => s x i-((0+P1*m i:ℤ):ℝ))
      (fun i => u x i-((a i+P0*n i:ℤ):ℝ)))
    (hd : ∀ p m n x, HasDerivAt (G p m n) (G (p+1) m n x) x)
    (hB : ∀ p, 0 ≤ B p) (hb : ∀ p m n x, ‖G p m n x‖ ≤ B p) :
    let A : ℕ → ℝ → ℂ := fun p x => ∑' m, ∑' n, G p m n x
    (∀ x, A 0 x = v23612DoublePeriodization P0 P1 a F (s x) (u x)) ∧
    (∀ p x, HasDerivAt (A p) (A (p+1) x) x) ∧
    (∀ p, IntervalIntegrable (A p) volume 0 1) ∧
    (∀ p x, ‖A p x‖ ≤ (2*(R1/(P1:ℝ))+1)^d*((2*(R0/(P0:ℝ))+1)^d*B p)) := by
  dsimp only
  let H := fun (p : ℕ) (m : Fin d → ℤ) (x : ℝ) => ∑' n, G p m n x
  let S := fun (m : Fin d → ℤ) (x : ℝ) i => s x i-((0+P1*m i:ℤ):ℝ)
  have hinner : ∀ m, (∀ x, H 0 m x = v2361Periodization P0 a F (S m x) (u x)) ∧
      (∀ p x, HasDerivAt (H p m) (H (p+1) m x) x) := by
    intro m
    have hc := v23610_periodized_chain P0 hP0 a (S m) u R0 L0 hL0 F
      (fun p n x => G p m n x) (hbase m) hw hcU hLipU (fun p n x => hd p m n x)
    exact ⟨hc.1, hc.2.1⟩
  have hbound : ∀ p m x, ‖H p m x‖ ≤ (2*(R0/(P0:ℝ))+1)^d*B p := by
    intro p m x
    apply v23611_chain_bound P0 hP0 a u R0 hR0 (fun k n y => G k m n y) B hcU
    · intro n y hn
      rw [hbase] at hn
      exact hw _ _ hn
    · exact fun k n y => hd k m n y
    · exact hB
    · exact fun k n y => hb k m n y
  let F' := fun (u' s' : Fin d → ℝ) => v2361Periodization P0 a F s' u'
  have hsup : ∀ z w, F' z w ≠ 0 → ∀ i, |w i| ≤ R1 :=
    fun z w h => v23614_slow_support P0 a F R1 hs w z h
  have hbase' : ∀ m x, H 0 m x = F' (u x) (fun i => s x i-((0+P1*m i:ℤ):ℝ)) :=
    fun m x => (hinner m).1 x
  have hd' : ∀ p m x, HasDerivAt (H p m) (H (p+1) m x) x :=
    fun p m x => (hinner m).2 p x
  have hc := v23610_periodized_chain P1 hP1 0 u s R1 L1 hL1 F' H hbase' hsup hcS hLipS hd'
  refine ⟨hc.1, hc.2.1, hc.2.2.2, ?_⟩
  apply v23611_chain_bound P1 hP1 0 s R1 hR1 H (fun p => (2*(R0/(P0:ℝ))+1)^d*B p) hcS
  · intro m x hn
    rw [hbase'] at hn
    exact hsup _ _ hn
  · exact hd'
  · intro p
    have hp : 0 < (P0:ℝ) := by exact_mod_cast hP0
    have hb0 := hB p
    positivity
  · exact hbound

/-- The chain of the double lattice sum is its actual iterated derivative,
not just a recursively assigned sequence. -/
theorem v23614_chain_identification (A : ℕ → ℝ → ℂ)
    (hd : ∀ p x, HasDerivAt (A p) (A (p+1) x) x) :
    ∀ p, iteratedDeriv p (A 0) = A p := by
  intro p
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hd p x).deriv

/-! V236.15: remove separate endpoint, interval-integrability and absolute
summability assumptions from the Fourier interface. -/

/-- A globally differentiable coordinate chain for the actual periodic
slice automatically supplies all endpoint and integrability conditions. -/
theorem v23615_slice_conditions (D : ℕ) (j : Fin (D+1))
    (f : C(UnitAddTorus (Fin (D+1)), ℂ))
    (A : ℕ → UnitAddTorus (Fin D) → ℝ → ℂ)
    (hbase : ∀ z x, A 0 z x = f (j.insertNth (x : UnitAddCircle) z))
    (hd : ∀ p z x, HasDerivAt (A p z) (A (p+1) z x) x) :
    (∀ p z, IntervalIntegrable (A p z) volume 0 1) ∧
    (∀ p z, A p z 1 = A p z 0) := by
  refine ⟨?_, ?_⟩
  · intro p z
    exact (continuous_iff_continuousAt.mpr (fun x => (hd p z x).continuousAt)).intervalIntegrable 0 1
  · intro p z
    have hperiod : Function.Periodic (A 0 z) 1 := by
      intro x
      have he : ((x+1:ℝ):UnitAddCircle) = (x:UnitAddCircle) :=
        (QuotientAddGroup.eq_iff_sub_mem).mpr (by
          rw [show x+1-x = (1:ℝ) by ring]
          exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)
      simp only [hbase, he]
    have hp := v23692_periodic_chain (fun k => A k z) hperiod (fun k x => hd k z x) p 0
    simpa using hp

/-- All actual coefficient shells and absolute convergence follow from
uniform derivative envelopes on global coordinate chains. The first
bound controls the whole coefficient mass; the second allows arbitrary
positive tail powers. -/
theorem v23615_fourier_from_global_chains (D : ℕ)
    (f : C(UnitAddTorus (Fin (D+1)), ℂ))
    (A : Fin (D+1) → ℕ → UnitAddTorus (Fin D) → ℝ → ℂ)
    (B : ℕ → ℝ) (hB : ∀ p, 0 ≤ B p)
    (hf : ∀ x, ‖f x‖ ≤ B 0)
    (hbase : ∀ j z x, A j 0 z x = f (j.insertNth (x : UnitAddCircle) z))
    (hd : ∀ j p z x, HasDerivAt (A j p z) (A j (p+1) z x) x)
    (hb : ∀ j p z x, ‖A j p z x‖ ≤ B p) :
    let K := fun q : ℕ => (5:ℝ)^(D+1)*(B 0+B (D+1+q)*2^(D+1+q))
    (∀ q n, ∑ v : V2367Shell (D+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ K q/((2:ℝ)^n)^q) ∧
    Summable (fun v : Fin (D+1) → ℤ => ‖UnitAddTorus.mFourierCoeff f v‖) ∧
    (∑' v : Fin (D+1) → ℤ, ‖UnitAddTorus.mFourierCoeff f v‖) ≤ 2*K 1 ∧
    HasSum (fun v : Fin (D+1) → ℤ => UnitAddTorus.mFourierCoeff f v • UnitAddTorus.mFourier v) f := by
  dsimp only
  let K := fun q : ℕ => (5:ℝ)^(D+1)*(B 0+B (D+1+q)*2^(D+1+q))
  have hcond := fun j => v23615_slice_conditions D j f (A j) (hbase j) (hd j)
  have hs : ∀ q n, ∑ v : V2367Shell (D+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ K q/((2:ℝ)^n)^q := by
    intro q n
    exact v23692_shells_from_chains D q n f A (B 0) (B (D+1+q)) (hB 0) (hB _) hf hbase
      (fun j p z t _ => hd j p z t) (fun j p z => (hcond j).1 (p+1) z)
      (fun j p z => (hcond j).2 p z) (fun j z t _ => hb j (D+1+q) z t)
  have hK : 0 ≤ K 1 := by
    have h0 := hB 0
    have h1 := hB (D+1+1)
    dsimp [K]
    positivity
  have hgeo : ∀ n, ∑ v : V2367Shell (D+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ K 1*(1/2:ℝ)^n := by
    intro n
    have h := hs 1 n
    simpa only [pow_one, div_eq_mul_inv, ← inv_pow, show (2:ℝ)⁻¹ = 1/2 by norm_num] using h
  have ha := v2367_lattice_summable (D+1) (UnitAddTorus.mFourierCoeff f) (K 1) (1/2) hK
    (by norm_num) (by norm_num) hgeo
  exact ⟨hs, ha.1, ha.2, v2364_torus_reconstruction f ha.1⟩

end OpenAI086

#print axioms OpenAI086.v23614_slow_support
#print axioms OpenAI086.v23614_double_chain
#print axioms OpenAI086.v23614_chain_identification
#print axioms OpenAI086.v23615_slice_conditions
#print axioms OpenAI086.v23615_fourier_from_global_chains

namespace OpenAI086
open scoped BigOperators
open MeasureTheory Filter Topology

/-- Real representatives of the remaining torus coordinates. Continuity
of the representative choice in z is neither required nor asserted. -/
noncomputable def v23615RealLift (z : UnitAddCircle) : ℝ :=
  Classical.choose ((QuotientAddGroup.isOpenQuotientMap_mk
    (N := AddSubgroup.zmultiples (1:ℝ))).surjective z)

theorem v23615_real_lift (z : UnitAddCircle) : (v23615RealLift z : UnitAddCircle) = z :=
  Classical.choose_spec ((QuotientAddGroup.isOpenQuotientMap_mk
    (N := AddSubgroup.zmultiples (1:ℝ))).surjective z)

noncomputable def v23615Slice {D : ℕ} (j : Fin (D+1)) (z : UnitAddTorus (Fin D))
    (x : ℝ) : Fin (D+1) → ℝ := j.insertNth x (fun i => v23615RealLift (z i))

theorem v23615_slice_lift {D : ℕ} (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (x : ℝ) :
    (fun i => (v23615Slice j z x i : UnitAddCircle)) = j.insertNth (x : UnitAddCircle) z := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k,rfl⟩
  · simp [v23615Slice]
  · simp [v23615Slice, v23615_real_lift]

/-- A coordinate of the real slice is either the identity or a constant.
The affine slope and its Lipschitz bound are independent of the lift. -/
theorem v23615_slice_affine {D : ℕ} (j i : Fin (D+1)) (z : UnitAddTorus (Fin D)) :
    (fun x => v23615Slice j z x i) = id ∨
      ∃ c : ℝ, (fun x => v23615Slice j z x i) = fun _ => c := by
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k,rfl⟩
  · left; funext x; simp [v23615Slice]
  · right; exact ⟨v23615RealLift (z k), by funext x; simp [v23615Slice]⟩

/-- Coordinate path continuity and Lipschitz bound after normalization. -/
theorem v23615_scaled_slice {D : ℕ} (j i : Fin (D+1)) (z : UnitAddTorus (Fin D))
    (P : ℝ) (hP : 0 ≤ P) :
    Continuous (fun x => P*v23615Slice j z x i) ∧
      (∀ t t', |P*v23615Slice j z t i-P*v23615Slice j z t' i| ≤ P*|t-t'|) := by
  rcases v23615_slice_affine j i z with h | ⟨c,h⟩
  · have he : ∀ x, v23615Slice j z x i = x := fun x => congrFun h x
    simp only [he]
    refine ⟨continuous_const.mul continuous_id, ?_⟩
    intro t t'
    rw [← mul_sub, abs_mul, abs_of_nonneg hP]
  · have he : ∀ x, v23615Slice j z x i = c := fun x => congrFun h x
    simp only [he]
    refine ⟨continuous_const, ?_⟩
    intro t t'
    simpa using mul_nonneg hP (abs_nonneg (t-t'))

/-- Exact finite-indexed torus descent for the normalized two-period
chart. The maps l and r can be chosen as the two blocks of Fin (2*d).
This version feeds directly into the existing Fin-indexed Fourier lemmas. -/
theorem v23615_fin_chart_torus {d D : ℕ} (l r : Fin d → Fin (D+1))
    (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hF : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F p.1 p.2))
    (R0 R1 : ℝ) (hs : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R1)
    (hw : ∀ s w, F s w ≠ 0 → ∀ i, |w i| ≤ R0) :
    ∃ f : C(UnitAddTorus (Fin (D+1)), ℂ), ∀ x : Fin (D+1) → ℝ,
      f (fun i => (x i : UnitAddCircle)) = v23612DoublePeriodization P0 P1 a F
        (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i)) := by
  let G := fun x : Fin (D+1) → ℝ => v23612DoublePeriodization P0 P1 a F
    (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i))
  apply v23613_torus_descent G
  · exact (v23612_double_continuous P0 P1 hP0 hP1 a F hF R0 R1 hs hw).comp
      ((continuous_pi (fun i => continuous_const.mul (continuous_apply (l i)))).prodMk
        (continuous_pi (fun i => continuous_const.mul (continuous_apply (r i)))))
  · intro x m
    dsimp [G]
    simp only [mul_add]
    rw [v23612_slow_period P0 P1 a (fun i => m (l i)) F,
      v23612_horizontal_period P0 P1 a (fun i => m (r i)) F]

/-- End-to-end Fourier expansion for a single double-periodized residue
amplitude, assuming smooth translated coordinate paths and their uniform
individual derivative budget. No Fourier decay or summability hypothesis.
For the original paper, these path bounds must be derived from the
Gevrey cutoffs and bounded phase parameters. -/
theorem v23615_double_chart_fourier {d D : ℕ} (l r : Fin d → Fin (D+1))
    (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1) (a : Fin d → ℤ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hF : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F p.1 p.2))
    (R0 R1 : ℝ) (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1)
    (hs : ∀ s w, F s w ≠ 0 → ∀ i, |s i| ≤ R1)
    (hw : ∀ s w, F s w ≠ 0 → ∀ i, |w i| ≤ R0)
    (B : ℕ → ℝ) (hB : ∀ p, 0 ≤ B p) :
    let g := fun (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (m n : Fin d → ℤ) (x : ℝ) =>
      F (fun i => (P1:ℝ)*v23615Slice j z x (l i)-((0+P1*m i:ℤ):ℝ))
        (fun i => (P0:ℝ)*v23615Slice j z x (r i)-((a i+P0*n i:ℤ):ℝ))
    (∀ j z m n (p : ℕ), ContDiff ℝ p (g j z m n)) →
    (∀ j z m n p x, ‖iteratedDeriv p (g j z m n) x‖ ≤ B p) →
    let C := (2*(R1/(P1:ℝ))+1)^d*(2*(R0/(P0:ℝ))+1)^d
    let K := fun q : ℕ => (5:ℝ)^(D+1)*(C*B 0+C*B (D+1+q)*2^(D+1+q))
    ∃ f : C(UnitAddTorus (Fin (D+1)), ℂ),
      (∀ x : Fin (D+1) → ℝ, f (fun i => (x i : UnitAddCircle)) =
        v23612DoublePeriodization P0 P1 a F (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i))) ∧
      (∀ q n, ∑ v : V2367Shell (D+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ K q/((2:ℝ)^n)^q) ∧
      Summable (fun v : Fin (D+1) → ℤ => ‖UnitAddTorus.mFourierCoeff f v‖) ∧
      (∑' v : Fin (D+1) → ℤ, ‖UnitAddTorus.mFourierCoeff f v‖) ≤ 2*K 1 ∧
      HasSum (fun v : Fin (D+1) → ℤ => UnitAddTorus.mFourierCoeff f v • UnitAddTorus.mFourier v) f ∧
      (∀ x : Fin (D+1) → ℝ, 2*R1 < (P1:ℝ) → (∀ i, |(P1:ℝ)*x (l i)| ≤ R1) →
        (∑' v : Fin (D+1) → ℤ, UnitAddTorus.mFourierCoeff f v * ∏ j, v115Phase ((v j:ℝ)*x j)) =
          v2361Periodization P0 a F (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i))) := by
  dsimp only
  intro hg hb
  obtain ⟨f,hf⟩ := v23615_fin_chart_torus l r P0 P1 hP0 hP1 a F hF R0 R1 hs hw
  let g := fun (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (m n : Fin d → ℤ) (x : ℝ) =>
    F (fun i => (P1:ℝ)*v23615Slice j z x (l i)-((0+P1*m i:ℤ):ℝ))
      (fun i => (P0:ℝ)*v23615Slice j z x (r i)-((a i+P0*n i:ℤ):ℝ))
  let A := fun j (p : ℕ) z x => ∑' m : Fin d → ℤ, ∑' n : Fin d → ℤ, iteratedDeriv p (g j z m n) x
  let C := (2*(R1/(P1:ℝ))+1)^d*(2*(R0/(P0:ℝ))+1)^d
  have h0 : 0 < (P0:ℝ) := by exact_mod_cast hP0
  have h1 : 0 < (P1:ℝ) := by exact_mod_cast hP1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : ∀ j z, (∀ x, A j 0 z x = f (j.insertNth (x : UnitAddCircle) z)) ∧
      (∀ p x, HasDerivAt (A j p z) (A j (p+1) z x) x) ∧
      (∀ p x, ‖A j p z x‖ ≤ C*B p) := by
    intro j z
    let s := fun x i => (P1:ℝ)*v23615Slice j z x (l i)
    let u := fun x i => (P0:ℝ)*v23615Slice j z x (r i)
    have hd := v23614_double_chain P0 P1 hP0 hP1 a F s u R0 R1 (P0:ℝ) (P1:ℝ)
      hR0 hR1 h0.le h1.le hs hw
      (fun i => (v23615_scaled_slice j (l i) z (P1:ℝ) h1.le).1)
      (fun i => (v23615_scaled_slice j (r i) z (P0:ℝ) h0.le).1)
      (fun t t' i => (v23615_scaled_slice j (l i) z (P1:ℝ) h1.le).2 t t')
      (fun t t' i => (v23615_scaled_slice j (r i) z (P0:ℝ) h0.le).2 t t')
      (fun p m n x => iteratedDeriv p (g j z m n) x) B
      (fun m n x => by simp [g,s,u])
      (fun p m n x => v23610_smooth_chain (fun n' => g j z m n') (fun n' k => hg j z m n' k) p n x)
      hB (hb j z)
    refine ⟨?_, hd.2.1, ?_⟩
    · intro x
      have he := hf (v23615Slice j z x)
      rw [v23615_slice_lift] at he
      exact (hd.1 x).trans he.symm
    · intro p x
      simpa only [C, mul_assoc] using hd.2.2.2 p x
  have hfbound : ∀ y, ‖f y‖ ≤ C*B 0 := by
    intro y
    let j : Fin (D+1) := 0
    let z : UnitAddTorus (Fin D) := fun i => y (j.succAbove i)
    let x := v23615RealLift (y j)
    have he : j.insertNth (x : UnitAddCircle) z = y := by
      funext i
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k,rfl⟩
      · simp [x, v23615_real_lift]
      · simp [z]
    rw [← he, ← (hc j z).1 x]
    exact (hc j z).2.2 0 x
  have h := v23615_fourier_from_global_chains D f A (fun p => C*B p)
    (fun p => mul_nonneg hC (hB p)) hfbound
    (fun j z x => (hc j z).1 x) (fun j p z x => (hc j z).2.1 p x)
    (fun j p z x => (hc j z).2.2 p x)
  refine ⟨f,hf,h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  intro x hP hx
  calc
    _ = f (fun i => (x i : UnitAddCircle)) := by
      simpa only [v2364_torus_real_lift, smul_eq_mul] using
        v2364_torus_pointwise f h.2.1 (fun i => (x i : UnitAddCircle))
    _ = _ := by rw [hf x, v23612_slow_agreement P0 P1 a F _ _ R1 hP hR1 hx hs]

end OpenAI086

#print axioms OpenAI086.v23615_real_lift
#print axioms OpenAI086.v23615_slice_lift
#print axioms OpenAI086.v23615_slice_affine
#print axioms OpenAI086.v23615_scaled_slice
#print axioms OpenAI086.v23615_fin_chart_torus
#print axioms OpenAI086.v23615_double_chart_fourier

namespace OpenAI086
open scoped BigOperators
open Filter Topology

/-! V236.16: derive actual coordinate-path estimates from mixed Fréchet
partials, rather than assuming bounds on the composed cutoff paths. -/

/-- Affine restriction of a smooth function: evaluate the actual Fréchet
jet on repeated copies of the velocity. Translation is unrestricted. -/
theorem v23616_affine_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (v b : E) (hf : ∀ n : ℕ, ContDiff ℝ n f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => f (t • v + b)) x =
      iteratedFDeriv ℝ k f (x • v + b) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let F := fun y : E => f (y+b)
  have hF : ContDiff ℝ k F := (hf k).comp (contDiff_id.add contDiff_const)
  have h := L.iteratedFDeriv_comp_right hF x (i := k) (by exact le_rfl)
  have he := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℂ => T (fun _ => 1)) h
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at he
  change iteratedDeriv k (fun t => f (t • v+b)) x =
    iteratedFDeriv ℝ k F (x • v) (fun _ => v) at he
  rw [show iteratedFDeriv ℝ k F (x • v) = iteratedFDeriv ℝ k f (x • v+b) from
    iteratedFDeriv_comp_add_right k b (x • v)] at he
  exact he

/-- The mixed partial envelope, evaluated on coordinate basis vectors.
It does not assert a bound on an affine-composed function. -/
def V23616MixedBound {d : ℕ} (f : (Fin d → ℝ) → ℂ) (G : ℕ → ℝ) : Prop :=
  ∀ k x (ι : Fin k → Fin d),
    ‖iteratedFDeriv ℝ k f x (fun j => Pi.single (ι j) (1:ℝ))‖ ≤ G k

/-- Expanding the repeated direction in the coordinate basis costs at
most d^k terms. This also handles the empty derivative and d=0. -/
theorem v23616_mixed_diagonal {d k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin d → ℝ) ℂ) (v : Fin d → ℝ) (G M : ℝ)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hv : ∀ i, |v i| ≤ M)
    (hT : ∀ ι : Fin k → Fin d, ‖T (fun j => Pi.single (ι j) (1:ℝ))‖ ≤ G) :
    ‖T (fun _ => v)‖ ≤ G*((d:ℝ)*M)^k := by
  classical
  have hvec : (∑ i : Fin d, v i • Pi.single i (1:ℝ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hex : T (fun _ => v) = ∑ ι : Fin k → Fin d,
      T (fun j => v (ι j) • Pi.single (ι j) (1:ℝ)) := by
    conv_lhs => rw [← hvec]
    exact T.toMultilinearMap.map_sum (fun (_ : Fin k) (i : Fin d) => v i • Pi.single i (1:ℝ))
  rw [hex]
  calc
    _ ≤ ∑ ι : Fin k → Fin d, ‖T (fun j => v (ι j) • Pi.single (ι j) (1:ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _ι : Fin k → Fin d, M^k*G := by
      apply Finset.sum_le_sum
      intro ι _
      rw [show T (fun j => v (ι j) • Pi.single (ι j) (1:ℝ)) =
          (∏ j, v (ι j)) • T (fun j => Pi.single (ι j) (1:ℝ)) from
          T.toMultilinearMap.map_smul_univ _ _, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
      have hp : (∏ j : Fin k, |v (ι j)|) ≤ M^k := by
        calc
          _ ≤ ∏ _j : Fin k, M := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hv (ι j))
          _ = _ := by simp
      exact mul_le_mul hp (hT ι) (norm_nonneg _) (pow_nonneg hM k)
    _ = _ := by simp [Fintype.card_fun, nsmul_eq_mul, mul_pow, mul_assoc, mul_left_comm, mul_comm]

/-- Affine cutoff bounds follow from the actual mixed derivative budget. -/
theorem v23616_affine_cutoff {d : ℕ} (f : (Fin d → ℝ) → ℂ) (v b : Fin d → ℝ)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (G : ℕ → ℝ) (hG : ∀ k, 0 ≤ G k)
    (h : V23616MixedBound f G) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ i, |v i| ≤ M)
    (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ => f (t • v+b)) x‖ ≤ G k*((d:ℝ)*M)^k := by
  rw [v23616_affine_deriv f v b hf k x]
  exact v23616_mixed_diagonal _ v (G k) M (hG k) hM hv (h k _)

/-- Gevrey mixed bounds imply one finite-horizon exponential budget.
The same base works for every order up to N. -/
theorem v23616_gevrey_horizon (H : ℝ) (hH : 1 ≤ H) (s N k : ℕ) (hk : k ≤ N) :
    H^(s*(k+1))*((k+1:ℕ):ℝ)^(s*(k+1)) ≤
      ((H*((N+1:ℕ):ℝ))^s) * ((H*((N+1:ℕ):ℝ))^s)^k := by
  have h0 : 0 ≤ H := by linarith
  have h1 : ((k+1:ℕ):ℝ) ≤ ((N+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hk
  calc
    _ = (H*((k+1:ℕ):ℝ))^(s*(k+1)) := by rw [mul_pow]
    _ ≤ (H*((N+1:ℕ):ℝ))^(s*(k+1)) :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 h0) _
    _ = _ := by rw [pow_mul, pow_succ]; ring

/-- Uniform affine path bound for any cutoff satisfying the paper's
mixed Gevrey envelope, with an explicit rate. -/
theorem v23616_gevrey_cutoff {d : ℕ} (f : (Fin d → ℝ) → ℂ) (v b : Fin d → ℝ)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (H M : ℝ) (hH : 1 ≤ H) (hM : 0 ≤ M)
    (s N k : ℕ) (hk : k ≤ N) (hv : ∀ i, |v i| ≤ M)
    (h : V23616MixedBound f (fun p => H^(s*(p+1))*((p+1:ℕ):ℝ)^(s*(p+1)))) (x : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ => f (t • v+b)) x‖ ≤
      (H*((N+1:ℕ):ℝ))^s * (((H*((N+1:ℕ):ℝ))^s)*((d:ℝ)*M))^k := by
  have h0 : 0 ≤ H := by linarith
  calc
    _ ≤ (H^(s*(k+1))*((k+1:ℕ):ℝ)^(s*(k+1)))*((d:ℝ)*M)^k :=
      v23616_affine_cutoff f v b hf _ (fun p => by positivity) h M hM hv k x
    _ ≤ (((H*((N+1:ℕ):ℝ))^s)*((H*((N+1:ℕ):ℝ))^s)^k)*((d:ℝ)*M)^k :=
      mul_le_mul_of_nonneg_right (v23616_gevrey_horizon H hH s N k hk) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Polynomial bilinear phase as used in the actual residue amplitude. -/
def v23616Bilinear {d : ℕ} (C : Fin d → Fin d → ℝ) (u v : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, u i*C i j*v j

/-- Uniform entrywise matrix estimate, independent of unbounded original
oscillation parameters. -/
theorem v23616_bilinear_bound {d : ℕ} (C : Fin d → Fin d → ℝ) (u v : Fin d → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hC : ∀ i j, |C i j| ≤ M)
    (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ M) :
    |v23616Bilinear C u v| ≤ (d:ℝ)^2*M^3 := by
  unfold v23616Bilinear
  calc
    _ ≤ ∑ i : Fin d, |∑ j : Fin d, u i*C i j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |u i*C i j*v j| := Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, M*M*M := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hu i) (hC i j) (abs_nonneg _) hM) (hv j) (abs_nonneg _) (mul_nonneg hM hM)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Expansion about a given point: no bound on the constant phase or
on the intercepts of the original affine paths is needed. -/
theorem v23616_bilinear_affine {d : ℕ} (C : Fin d → Fin d → ℝ)
    (u v U V : Fin d → ℝ) (t : ℝ) :
    v23616Bilinear C (fun i => u i+t*U i) (fun i => v i+t*V i) =
      v23616Bilinear C U V*t^2 +
      (v23616Bilinear C U v+v23616Bilinear C u V)*t + v23616Bilinear C u v := by
  unfold v23616Bilinear
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Centered quadratic coefficients of the actual amplitude phase. -/
theorem v23616_chart_phase_affine {d : ℕ} (Cs Ca : Fin d → Fin d → ℝ)
    (s w S W : Fin d → ℝ) (t : ℝ) :
    v23616Bilinear Cs (fun i => w i+t*W i) (fun i => w i+t*W i)/2 +
      v23616Bilinear Ca (fun i => s i+t*S i) (fun i => w i+t*W i) =
    (v23616Bilinear Cs W W/2+v23616Bilinear Ca S W)*t^2 +
      ((v23616Bilinear Cs W w+v23616Bilinear Cs w W)/2+
        v23616Bilinear Ca S w+v23616Bilinear Ca s W)*t +
      (v23616Bilinear Cs w w/2+v23616Bilinear Ca s w) := by
  rw [v23616_bilinear_affine, v23616_bilinear_affine]
  ring

/-- Two rate conditions for the centered phase, derived from bounded
coordinate values, velocities and matrix entries. -/
theorem v23616_chart_phase_rates {d : ℕ} (Cs Ca : Fin d → Fin d → ℝ)
    (s w S W : Fin d → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hCs : ∀ i j, |Cs i j| ≤ M) (hCa : ∀ i j, |Ca i j| ≤ M)
    (hs : ∀ i, |s i| ≤ M) (hw : ∀ i, |w i| ≤ M)
    (hS : ∀ i, |S i| ≤ M) (hW : ∀ i, |W i| ≤ M) :
    let a := v23616Bilinear Cs W W/2+v23616Bilinear Ca S W
    let b := (v23616Bilinear Cs W w+v23616Bilinear Cs w W)/2+
      v23616Bilinear Ca S w+v23616Bilinear Ca s W
    let B := 1+3*(d:ℝ)^2*M^3*‖v2362Rate (-1)‖
    |b|*‖v2362Rate (-1)‖ ≤ B ∧ |2*a|*‖v2362Rate (-1)‖ ≤ B^2 := by
  dsimp only
  have h0 : 0 ≤ M := by linarith
  have h1 := v23616_bilinear_bound Cs W W M h0 hCs hW hW
  have h2 := v23616_bilinear_bound Ca S W M h0 hCa hS hW
  have h3 := v23616_bilinear_bound Cs W w M h0 hCs hW hw
  have h4 := v23616_bilinear_bound Cs w W M h0 hCs hw hW
  have h5 := v23616_bilinear_bound Ca S w M h0 hCa hS hw
  have h6 := v23616_bilinear_bound Ca s W M h0 hCa hs hW
  have ha : |2*(v23616Bilinear Cs W W/2+v23616Bilinear Ca S W)| ≤ 3*(d:ℝ)^2*M^3 := by
    rw [show 2*(v23616Bilinear Cs W W/2+v23616Bilinear Ca S W) =
      v23616Bilinear Cs W W+2*v23616Bilinear Ca S W by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hb : |(v23616Bilinear Cs W w+v23616Bilinear Cs w W)/2+
        v23616Bilinear Ca S w+v23616Bilinear Ca s W| ≤ 3*(d:ℝ)^2*M^3 := by
    apply (abs_add_le _ _).trans
    have hh := abs_add_le ((v23616Bilinear Cs W w+v23616Bilinear Cs w W)/2) (v23616Bilinear Ca S w)
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
    have ht := abs_add_le (v23616Bilinear Cs W w) (v23616Bilinear Cs w W)
    linarith
  have hx : 0 ≤ 3*(d:ℝ)^2*M^3*‖v2362Rate (-1)‖ := by positivity
  constructor
  · have hh := mul_le_mul_of_nonneg_right hb (norm_nonneg (v2362Rate (-1)))
    linarith
  · have hh := mul_le_mul_of_nonneg_right ha (norm_nonneg (v2362Rate (-1)))
    nlinarith [sq_nonneg (3*(d:ℝ)^2*M^3*‖v2362Rate (-1)‖)]

end OpenAI086

#print axioms OpenAI086.v23616_affine_deriv
#print axioms OpenAI086.v23616_mixed_diagonal
#print axioms OpenAI086.v23616_affine_cutoff
#print axioms OpenAI086.v23616_gevrey_horizon
#print axioms OpenAI086.v23616_gevrey_cutoff
#print axioms OpenAI086.v23616_bilinear_bound
#print axioms OpenAI086.v23616_bilinear_affine
#print axioms OpenAI086.v23616_chart_phase_affine
#print axioms OpenAI086.v23616_chart_phase_rates

namespace OpenAI086
open scoped BigOperators
open Filter Topology

/-- Equality-selector velocity has at most d matrix contributions. -/
theorem v23616_selector_velocity {d : ℕ} (Ps : Fin d → Fin d → ℝ)
    (S W : Fin d → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hPs : ∀ i j, |Ps i j| ≤ M) (hS : ∀ i, |S i| ≤ M) (hW : ∀ i, |W i| ≤ M) :
    ∀ i, |S i - ∑ j, Ps i j*W j| ≤ M+(d:ℝ)*M^2 := by
  intro i
  calc
    _ ≤ |S i|+|∑ j, Ps i j*W j| := v24_abs_sub_le _ _
    _ ≤ M+∑ j, |Ps i j*W j| := add_le_add (hS i) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ M+∑ _j : Fin d, M*M := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hPs i j) (hW j) (abs_nonneg _) (by linarith)
    _ = _ := by simp [nsmul_eq_mul, pow_two]; ring

/-- The actual chart is smooth along every affine path; the intercepts
are not part of the quantitative budget. -/
theorem v23616_chart_affine_smooth {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N0 : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (s w S W : Fin d → ℝ)
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ) (hη : ∀ n : ℕ, ContDiff ℝ n η)
    (hE : ∀ n : ℕ, ContDiff ℝ n E) (k : ℕ) :
    ContDiff ℝ k (fun t : ℝ => v23610ChartAmplitude Cs Ca Ps N0 χ η E
      (fun i => s i+t*S i) (fun i => w i+t*W i)) := by
  have hc := hχ k
  have he := hE k
  have hη' := hη k
  unfold v23610ChartAmplitude v115Phase
  fun_prop

/-- Uniform all-order envelope for the actual three-cutoff quadratic
amplitude on affine paths. Outside the two support boxes, every
summand derivative vanishes, so phase rates are needed only inside. -/
theorem v23616_actual_chart_bound {d : ℕ}
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N0 : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (s w S W : Fin d → ℝ)
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ) (hη : ∀ n : ℕ, ContDiff ℝ n η)
    (hE : ∀ n : ℕ, ContDiff ℝ n E)
    (H M : ℝ) (hH : 1 ≤ H) (hM : 1 ≤ M) (g k : ℕ)
    (hχG : V23616MixedBound χ (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hηG : V23616MixedBound η (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hEG : V23616MixedBound E (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hCs : ∀ i j, |Cs i j| ≤ M) (hCa : ∀ i j, |Ca i j| ≤ M)
    (hPs : ∀ i j, |Ps i j| ≤ M) (hS : ∀ i, |S i| ≤ M) (hW : ∀ i, |W i| ≤ M)
    (hsupp : ∀ y, η y ≠ 0 → ∀ i, |y i| ≤ M)
    (hwsupp : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ M) (x : ℝ) :
    let G := (H*((k+1:ℕ):ℝ))^g
    let V := M+(d:ℝ)*M^2
    let B := 1+3*(d:ℝ)^2*M^3*‖v2362Rate (-1)‖
    let A := G*(d:ℝ)*V+((k+1:ℕ):ℝ)*B
    ‖iteratedDeriv k (fun t : ℝ => v23610ChartAmplitude Cs Ca Ps N0 χ η E
      (fun i => s i+t*S i) (fun i => w i+t*W i)) x‖ ≤ G^3*(4*A)^k := by
  dsimp only
  let G := (H*((k+1:ℕ):ℝ))^g
  let V := M+(d:ℝ)*M^2
  let B := 1+3*(d:ℝ)^2*M^3*‖v2362Rate (-1)‖
  let A := G*(d:ℝ)*V+((k+1:ℕ):ℝ)*B
  have h0 : 0 ≤ M := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hMV : M ≤ V := by
    dsimp [V]
    exact le_add_of_nonneg_right (by positivity)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  let s' := fun i => s i+x*S i
  let w' := fun i => w i+x*W i
  let F := fun t : ℝ => v23610ChartAmplitude Cs Ca Ps N0 χ η E
    (fun i => s i+t*S i) (fun i => w i+t*W i)
  let Fc := fun t : ℝ => v23610ChartAmplitude Cs Ca Ps N0 χ η E
    (fun i => s' i+t*S i) (fun i => w' i+t*W i)
  have hshift : Fc = fun t => F (t+x) := by
    funext t
    dsimp [Fc,F,s',w']
    congr 1 <;> funext i <;> ring
  have hder : iteratedDeriv k Fc 0 = iteratedDeriv k F x := by
    rw [hshift, iteratedDeriv]
    rw [iteratedFDeriv_comp_add_right]
    simp [iteratedDeriv]
  change ‖iteratedDeriv k F x‖ ≤ G^3*(4*A)^k
  rw [← hder]
  have hsm : ∀ n : ℕ, ContDiff ℝ n Fc := fun n =>
    v23616_chart_affine_smooth Cs Ca Ps N0 χ η E s' w' S W hχ hη hE n
  by_cases hsupport : (∀ i, |s' i| ≤ M) ∧ (∀ i, |w' i| ≤ M)
  · let ss := fun t i => s' i+t*S i
    let ww := fun t i => w' i+t*W i
    let ee := fun t i => ss t i-(∑ j, Ps i j*ww t j)-N0 i
    let ev := fun i => S i-∑ j, Ps i j*W j
    let eb := fun i => s' i-(∑ j, Ps i j*w' j)-N0 i
    have hse : ss = fun t : ℝ => t • S+s' := by funext t i; simp [ss, smul_eq_mul]; ring
    have hwe : ww = fun t : ℝ => t • W+w' := by funext t i; simp [ww, smul_eq_mul]; ring
    have hee : ee = fun t : ℝ => t • ev+eb := by
      funext t i
      simp only [ee,ss,ww,ev,eb,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      ring_nf
    let a := v23616Bilinear Cs W W/2+v23616Bilinear Ca S W
    let b := (v23616Bilinear Cs W w'+v23616Bilinear Cs w' W)/2+
        v23616Bilinear Ca S w'+v23616Bilinear Ca s' W
    let c := v23616Bilinear Cs w' w'/2+v23616Bilinear Ca s' w'
    have hphase : (fun t : ℝ => v115Phase (v23616Bilinear Cs (ww t) (ww t)/2+
        v23616Bilinear Ca (ss t) (ww t))) = v2368QuadraticJet a b c 0 := by
      funext t
      rw [show v2368QuadraticJet a b c 0 t = v2362Mode (-1) (a*t^2+b*t+c) by rfl,
        v2362_mode_phase]
      congr 1
      simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul]
      exact v23616_chart_phase_affine Cs Ca s' w' S W t
    have hrate := v23616_chart_phase_rates Cs Ca s' w' S W M hM hCs hCa hsupport.1 hsupport.2 hS hW
    have hcutrate : G*((d:ℝ)*V) ≤ A := by dsimp [A]; rw [← mul_assoc]; linarith [mul_nonneg (show 0 ≤ ((k+1:ℕ):ℝ) by positivity) hB0]
    have hprate : ((k+1:ℕ):ℝ)*B ≤ A := by dsimp [A]; linarith [mul_nonneg (mul_nonneg hG0 (show 0 ≤ (d:ℝ) by positivity)) hV0]
    have cut {f : (Fin d → ℝ) → ℂ} (v u : Fin d → ℝ)
        (hf : ∀ n : ℕ, ContDiff ℝ n f)
        (hb : V23616MixedBound f (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
        (hv : ∀ i, |v i| ≤ V) : ∀ p ≤ k,
        ‖iteratedDeriv p (fun t : ℝ => f (t • v+u)) 0‖ ≤ G*A^p := by
      intro p hp
      have hh := v23616_gevrey_cutoff f v u hf H V hH hV0 g k p hp hv hb 0
      exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcutrate _) hG0)
    have hηb := cut S s' hη hηG (fun i => (hS i).trans hMV)
    have hχb := cut W w' hχ hχG (fun i => (hW i).trans hMV)
    have hEb := cut ev eb hE hEG (v23616_selector_velocity Ps S W M hM hPs hS hW)
    have hp : ∀ p ≤ k, ‖iteratedDeriv p (v2368QuadraticJet a b c 0) 0‖ ≤ (1:ℝ)*A^p := by
      intro p hp
      have hh := v23612_quadratic_horizon a b c 0 B k p hp hB0
        (by simpa [a,b,B] using hrate.1) (by simpa [a,B] using hrate.2)
      simpa using hh.trans (pow_le_pow_left₀ (by positivity) hprate _)
    have hf : ∀ n : ℕ, ContDiff ℝ n (fun t => η (ss t)) := by
      intro n; rw [hse]; exact (hη n).comp (by fun_prop)
    have hg' : ∀ n : ℕ, ContDiff ℝ n (fun t => χ (ww t)) := by
      intro n; rw [hwe]; exact (hχ n).comp (by fun_prop)
    have he' : ∀ n : ℕ, ContDiff ℝ n (fun t => E (ee t)) := by
      intro n; rw [hee]; exact (hE n).comp (by fun_prop)
    have hl : ∀ n : ℕ, ContDiff ℝ n (v2368QuadraticJet a b c 0) := by
      intro n
      change ContDiff ℝ n (fun t => v2362Mode (-1) (a*t^2+b*t+c))
      simp_rw [v2362_mode_phase]
      unfold v115Phase
      fun_prop
    have hprod := v23612_four_product (fun t => η (ss t)) (fun t => χ (ww t))
      (fun t => E (ee t)) (v2368QuadraticJet a b c 0) k k le_rfl hf hg' he' hl
      A G G G 1 hA0 hG0 hG0 hG0 (by norm_num) 0
      (by simpa only [hse] using hηb) (by simpa only [hwe] using hχb)
      (by simpa only [hee] using hEb) hp
    have hF : Fc = fun t => η (ss t)*χ (ww t)*E (ee t)*v2368QuadraticJet a b c 0 t := by
      funext t
      rw [← hphase]
      rfl
    rw [hF]
    simpa [pow_succ, mul_assoc] using hprod
  · have hz : iteratedDeriv k Fc 0 = 0 := by
      have hchain := fun p t => v23610_smooth_chain (fun _ : Unit => Fc) (fun _ n => hsm n) p () t
      by_cases hs : ∀ i, |s' i| ≤ M
      · have hwbad : ¬ (∀ i, |w' i| ≤ M) := fun hw => hsupport ⟨hs,hw⟩
        push_neg at hwbad
        obtain ⟨i,hi⟩ := hwbad
        let O : Set ℝ := {t | M < |w' i+t*W i|}
        have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
        have hmem : (0:ℝ) ∈ O := by simpa [O] using hi
        have hz0 : ∀ t ∈ O, iteratedDeriv 0 Fc t = 0 := by
          intro t ht
          simp only [iteratedDeriv_zero]
          by_contra hn
          have hχn : χ (fun j => w' j+t*W j) ≠ 0 := by
            intro h; exact hn (by simp [Fc,v23610ChartAmplitude,h])
          exact (not_lt_of_ge (hwsupp _ hχn i)) ht
        exact v23610_chain_zero_open (fun p => iteratedDeriv p Fc) O hO hz0 hchain k 0 hmem
      · push_neg at hs
        obtain ⟨i,hi⟩ := hs
        let O : Set ℝ := {t | M < |s' i+t*S i|}
        have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
        have hmem : (0:ℝ) ∈ O := by simpa [O] using hi
        have hz0 : ∀ t ∈ O, iteratedDeriv 0 Fc t = 0 := by
          intro t ht
          simp only [iteratedDeriv_zero]
          by_contra hn
          have hηn : η (fun j => s' j+t*S j) ≠ 0 := by
            intro h; exact hn (by simp [Fc,v23610ChartAmplitude,h])
          exact (not_lt_of_ge (hsupp _ hηn i)) ht
        exact v23610_chain_zero_open (fun p => iteratedDeriv p Fc) O hO hz0 hchain k 0 hmem
    rw [hz, norm_zero]
    positivity

end OpenAI086

#print axioms OpenAI086.v23616_selector_velocity
#print axioms OpenAI086.v23616_chart_affine_smooth
#print axioms OpenAI086.v23616_actual_chart_bound

namespace OpenAI086
open scoped BigOperators

/-- Budget shared by all residue indices and all Fourier coordinate slices. -/
noncomputable def v23616Budget (d g : ℕ) (H M : ℝ) (k : ℕ) : ℝ :=
  let G := (H*((k+1:ℕ):ℝ))^g
  let V := M+(d:ℝ)*M^2
  let B := 1+3*(d:ℝ)^2*M^3*‖v2362Rate (-1)‖
  let A := G*(d:ℝ)*V+((k+1:ℕ):ℝ)*B
  G^3*(4*A)^k

/-- Concrete affine parametrization of translated slices. The intercepts
can be arbitrarily large, while the velocities are bounded by the period. -/
theorem v23616_slice_translated_affine {d D : ℕ} (l : Fin d → Fin (D+1))
    (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (P : ℝ) (hP : 0 ≤ P)
    (c : Fin d → ℝ) :
    ∃ s S : Fin d → ℝ, (∀ i, |S i| ≤ P) ∧
      (∀ x i, P*v23615Slice j z x (l i)-c i = s i+x*S i) := by
  classical
  let S := fun i => if l i = j then P else 0
  let s := fun i => P*v23615Slice j z 0 (l i)-c i
  refine ⟨s,S,?_,?_⟩
  · intro i; by_cases h : l i=j <;> simp [S,h,abs_of_nonneg hP,hP]
  · intro x i
    rcases Fin.eq_self_or_eq_succAbove j (l i) with h | ⟨m,hm⟩
    · simp [s,S,h,v23615Slice]; ring
    · have hn : l i ≠ j := by rw [hm]; exact Fin.succAbove_ne _ _
      simp [s,S,hn,hm,v23615Slice]

/-- Actual coordinate smoothness and quantitative derivative bounds for
all residue indices, with no derivative hypothesis on a composed path. -/
theorem v23616_actual_slice_bounds {d D : ℕ} (l r : Fin d → Fin (D+1))
    (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1) (a : Fin d → ℤ)
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N0 : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (H M : ℝ) (hH : 1 ≤ H) (hM : 1 ≤ M) (g : ℕ)
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ) (hη : ∀ n : ℕ, ContDiff ℝ n η) (hE : ∀ n : ℕ, ContDiff ℝ n E)
    (hχG : V23616MixedBound χ (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hηG : V23616MixedBound η (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hEG : V23616MixedBound E (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hCs : ∀ i j, |Cs i j| ≤ M) (hCa : ∀ i j, |Ca i j| ≤ M) (hPs : ∀ i j, |Ps i j| ≤ M)
    (hperiod0 : (P0:ℝ) ≤ M) (hperiod1 : (P1:ℝ) ≤ M)
    (hsupp : ∀ y, η y ≠ 0 → ∀ i, |y i| ≤ M)
    (hwsupp : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ M) :
    let F := v23610ChartAmplitude Cs Ca Ps N0 χ η E
    let path := fun (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (m n : Fin d → ℤ) (x : ℝ) =>
      F (fun i => (P1:ℝ)*v23615Slice j z x (l i)-((0+P1*m i:ℤ):ℝ))
        (fun i => (P0:ℝ)*v23615Slice j z x (r i)-((a i+P0*n i:ℤ):ℝ))
    (∀ j z m n k, ContDiff ℝ k (path j z m n)) ∧
      (∀ j z m n k x, ‖iteratedDeriv k (path j z m n) x‖ ≤ v23616Budget d g H M k) := by
  dsimp only
  have h0 : (0:ℝ) ≤ P0 := by exact_mod_cast hP0.le
  have h1 : (0:ℝ) ≤ P1 := by exact_mod_cast hP1.le
  have haff (j : Fin (D+1)) (z : UnitAddTorus (Fin D)) (m n : Fin d → ℤ) :
      ∃ s w S W : Fin d → ℝ, (∀ i, |S i| ≤ M) ∧ (∀ i, |W i| ≤ M) ∧
        (fun x : ℝ => v23610ChartAmplitude Cs Ca Ps N0 χ η E
          (fun i => (P1:ℝ)*v23615Slice j z x (l i)-((0+P1*m i:ℤ):ℝ))
          (fun i => (P0:ℝ)*v23615Slice j z x (r i)-((a i+P0*n i:ℤ):ℝ))) =
        (fun x : ℝ => v23610ChartAmplitude Cs Ca Ps N0 χ η E
          (fun i => s i+x*S i) (fun i => w i+x*W i)) := by
    obtain ⟨s,S,hS,hs⟩ := v23616_slice_translated_affine l j z (P1:ℝ) h1 (fun i => ((0+P1*m i:ℤ):ℝ))
    obtain ⟨w,W,hW,hw⟩ := v23616_slice_translated_affine r j z (P0:ℝ) h0 (fun i => ((a i+P0*n i:ℤ):ℝ))
    refine ⟨s,w,S,W,fun i => (hS i).trans hperiod1,fun i => (hW i).trans hperiod0,?_⟩
    funext x; simp only [hs,hw]
  constructor
  · intro j z m n k
    obtain ⟨s,w,S,W,hS,hW,he⟩ := haff j z m n
    rw [he]
    exact v23616_chart_affine_smooth Cs Ca Ps N0 χ η E s w S W hχ hη hE k
  · intro j z m n k x
    obtain ⟨s,w,S,W,hS,hW,he⟩ := haff j z m n
    rw [he]
    exact v23616_actual_chart_bound Cs Ca Ps N0 χ η E s w S W hχ hη hE H M hH hM g k
      hχG hηG hEG hCs hCa hPs hS hW hsupp hwsupp x

/-- Actual residue-family Fourier reconstruction from mixed Gevrey data.
This is stronger than V236.15: no composed derivative premise. The
finite family of residues, rational heights and global quasipolynomial
bookkeeping still have to be assembled to obtain all of Lemma 4.4. -/
theorem v23616_actual_chart_fourier {d D : ℕ} (l r : Fin d → Fin (D+1))
    (P0 P1 : ℤ) (hP0 : 0 < P0) (hP1 : 0 < P1) (a : Fin d → ℤ)
    (Cs Ca Ps : Fin d → Fin d → ℝ) (N0 : Fin d → ℝ)
    (χ η E : (Fin d → ℝ) → ℂ) (H M : ℝ) (hH : 1 ≤ H) (hM : 1 ≤ M) (g : ℕ)
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ) (hη : ∀ n : ℕ, ContDiff ℝ n η) (hE : ∀ n : ℕ, ContDiff ℝ n E)
    (hχG : V23616MixedBound χ (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hηG : V23616MixedBound η (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hEG : V23616MixedBound E (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hCs : ∀ i j, |Cs i j| ≤ M) (hCa : ∀ i j, |Ca i j| ≤ M) (hPs : ∀ i j, |Ps i j| ≤ M)
    (hperiod0 : (P0:ℝ) ≤ M) (hperiod1 : (P1:ℝ) ≤ M)
    (R0 R1 : ℝ) (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) (hRM0 : R0 ≤ M) (hRM1 : R1 ≤ M)
    (hsupp : ∀ y, η y ≠ 0 → ∀ i, |y i| ≤ R1)
    (hwsupp : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ R0) :
    let F := v23610ChartAmplitude Cs Ca Ps N0 χ η E
    let C := (2*(R1/(P1:ℝ))+1)^d*(2*(R0/(P0:ℝ))+1)^d
    let B := v23616Budget d g H M
    let K := fun q : ℕ => (5:ℝ)^(D+1)*(C*B 0+C*B (D+1+q)*2^(D+1+q))
    ∃ f : C(UnitAddTorus (Fin (D+1)), ℂ),
      (∀ x : Fin (D+1) → ℝ, f (fun i => (x i : UnitAddCircle)) =
        v23612DoublePeriodization P0 P1 a F (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i))) ∧
      (∀ q n, ∑ v : V2367Shell (D+1) n, ‖UnitAddTorus.mFourierCoeff f v.1‖ ≤ K q/((2:ℝ)^n)^q) ∧
      Summable (fun v : Fin (D+1) → ℤ => ‖UnitAddTorus.mFourierCoeff f v‖) ∧
      (∑' v : Fin (D+1) → ℤ, ‖UnitAddTorus.mFourierCoeff f v‖) ≤ 2*K 1 ∧
      HasSum (fun v : Fin (D+1) → ℤ => UnitAddTorus.mFourierCoeff f v • UnitAddTorus.mFourier v) f ∧
      (∀ x : Fin (D+1) → ℝ, 2*R1 < (P1:ℝ) → (∀ i, |(P1:ℝ)*x (l i)| ≤ R1) →
        (∑' v : Fin (D+1) → ℤ, UnitAddTorus.mFourierCoeff f v * ∏ j, v115Phase ((v j:ℝ)*x j)) =
          v2361Periodization P0 a F (fun i => (P1:ℝ)*x (l i)) (fun i => (P0:ℝ)*x (r i))) := by
  dsimp only
  have hF := v23613_chart_amplitude_continuous Cs Ca Ps N0 χ η E (hχ 0).continuous (hη 0).continuous (hE 0).continuous
  have hslow : ∀ s w, v23610ChartAmplitude Cs Ca Ps N0 χ η E s w ≠ 0 → ∀ i, |s i| ≤ R1 := by
    intro s w h
    apply hsupp s
    intro hz; exact h (by simp [v23610ChartAmplitude,hz])
  have hfast := v23610_chart_support Cs Ca Ps N0 χ η E R0 hwsupp
  have hb : ∀ k, 0 ≤ v23616Budget d g H M k := by
    intro k; unfold v23616Budget
    have : 0 ≤ H := by linarith
    have : 0 ≤ M := by linarith
    positivity
  have h := v23616_actual_slice_bounds l r P0 P1 hP0 hP1 a Cs Ca Ps N0 χ η E H M hH hM g
    hχ hη hE hχG hηG hEG hCs hCa hPs hperiod0 hperiod1
    (fun y hy i => (hsupp y hy i).trans hRM1) (fun y hy i => (hwsupp y hy i).trans hRM0)
  exact v23615_double_chart_fourier l r P0 P1 hP0 hP1 a _ hF R0 R1 hR0 hR1 hslow hfast
    (v23616Budget d g H M) hb h.1 h.2

end OpenAI086

#print axioms OpenAI086.v23616_slice_translated_affine
#print axioms OpenAI086.v23616_actual_slice_bounds
#print axioms OpenAI086.v23616_actual_chart_fourier

namespace OpenAI086
open scoped BigOperators

/-! V236.17: exact rational residue-family assembly and frequency bounds.
The finite support and equality cutoff are used before Fourier expansion. -/

def v23617MatVec {d : ℕ} (Ps : Fin d → Fin d → ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ∑ j, Ps i j*u j

def v23617SlowNumerator {d : ℕ} (K : Fin d → Fin d → ℤ) (n : Fin d → ℤ) : Fin d → ℤ :=
  fun i => ∑ j, K i j*n j

/-- The slow coordinate of a lattice point has exactly denominator q,
regardless of the magnitude of the real horizontal variable u. -/
theorem v23617_slow_identity {d : ℕ} (K : Fin d → Fin d → ℤ) (q : ℕ) (hq : 0 < q)
    (u : Fin d → ℝ) (n : Fin d → ℤ) :
    let Ps := fun i j => (K i j:ℝ)/(q:ℝ)
    ∀ i, v23617MatVec Ps u i - v23617MatVec Ps (fun j => u j-(n j:ℝ)) i =
      (v23617SlowNumerator K n i:ℝ)/(q:ℝ) := by
  dsimp only
  intro i
  unfold v23617MatVec v23617SlowNumerator
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A finite slow catalog, independent of the unbounded horizontal
frequency and of the lattice lift n. -/
theorem v23617_slow_catalog {d : ℕ} (K : Fin d → Fin d → ℤ) (q : ℕ) (hq : 0 < q)
    (u : Fin d → ℝ) (n : Fin d → ℤ) (B R S : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hK : ∀ i j, |(K i j:ℝ)/(q:ℝ)| ≤ B)
    (hs : ∀ i, |v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) u i| ≤ S)
    (hw : ∀ i, |u i-(n i:ℝ)| ≤ R) :
    v23617SlowNumerator K n ∈ v116LatticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R)) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  apply (v116_mem_lattice_box _ _ _).mpr
  intro i
  simp only [Pi.zero_apply, zero_sub, abs_neg]
  have h := v23617_slow_identity K q hq u n i
  have hn : |(v23617SlowNumerator K n i:ℝ)/(q:ℝ)| ≤ S+(d:ℝ)*B*R := by
    rw [← h]
    apply (v24_abs_sub_le _ _).trans
    apply add_le_add (hs i)
    unfold v23617MatVec
    calc
      _ ≤ ∑ j : Fin d, |((K i j:ℝ)/(q:ℝ))*(u j-(n j:ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, B*R := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_mul]
        exact mul_le_mul (hK i j) (hw j) (abs_nonneg _) hB
      _ = _ := by simp [nsmul_eq_mul]; ring
  rw [abs_div, abs_of_pos hq'] at hn
  have hh := (div_le_iff₀ hq').mp hn
  simpa [mul_comm] using hh

/-- The paper's equality selector exactly selects the slow numerator. -/
theorem v23617_slow_selector_matrix {d : ℕ} (K : Fin d → Fin d → ℤ) (q : ℕ) (hq : 0 < q)
    (E : (Fin d → ℝ) → ℂ) (hzero : E 0 = 1)
    (hsupp : ∀ w, (∃ i, 1/(3*(q:ℝ)) ≤ |w i|) → E w = 0)
    (u : Fin d → ℝ) (n b : Fin d → ℤ) :
    let Ps := fun i j => (K i j:ℝ)/(q:ℝ)
    E (fun i => v23617MatVec Ps u i - v23617MatVec Ps (fun j => u j-(n j:ℝ)) i - (b i:ℝ)/(q:ℝ)) =
      if v23617SlowNumerator K n = b then 1 else 0 := by
  dsimp only
  have h := v23617_slow_identity K q hq u n
  simp_rw [h]
  exact v2132_equality_cutoff q hq E hzero hsupp (v23617SlowNumerator K n) b

/-- The residue class catalog has exactly P^d elements. -/
noncomputable def v23617Residues (d P : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Ico (0:ℤ) (P:ℤ))

theorem v23617_residue_catalog {d P : ℕ} (hP : 0 < P) (n : Fin d → ℤ) :
    (fun i => n i % (P:ℤ)) ∈ v23617Residues d P := by
  classical
  have hP' : (0:ℤ) < P := by exact_mod_cast hP
  unfold v23617Residues
  rw [Fintype.mem_piFinset]
  intro i
  exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hP'.ne', Int.emod_lt_of_pos _ hP'⟩

theorem v23617_residue_card (d P : ℕ) : (v23617Residues d P).card = P^d := by
  classical
  unfold v23617Residues
  rw [Fintype.card_piFinset]
  simp

/-- The original support box is exactly the preimage of a residue box
inside each lattice class. This is the needed reindexing, not a new
unproved Fourier representation. -/
theorem v23617_residue_reindex {d : ℕ} (P : ℤ) (hP : 0 < P)
    (a : Fin d → ℤ) (ha : ∀ i, 0 ≤ a i ∧ a i < P)
    (u : Fin d → ℝ) (R : ℝ) (f : (Fin d → ℤ) → ℂ) :
    (∑ n ∈ v23610ResidueBox P a u R, f (fun i => a i+P*n i)) =
      ∑ n ∈ (v116LatticeBox u R).filter (fun n => (fun i => n i % P) = a), f n := by
  classical
  apply Finset.sum_bij (fun n _ i => a i+P*n i)
  · intro n hn
    refine Finset.mem_filter.mpr ⟨(v116_mem_lattice_box _ _ _).mpr ((v23610_mem_residue_box P hP a u R n).mp hn),?_⟩
    funext i
    rw [mul_comm P, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (ha i).1 (ha i).2]
  · intro n _ m _ he
    funext i
    have hh := congrFun he i
    exact mul_left_cancel₀ hP.ne' (add_left_cancel hh)
  · intro n hn
    obtain ⟨hu,ha'⟩ := Finset.mem_filter.mp hn
    let m := fun i => n i / P
    have hm : (fun i => a i+P*m i) = n := by
      funext i
      have hi := congrFun ha' i
      dsimp [m]
      rw [← hi]
      exact Int.emod_add_mul_ediv _ _
    refine ⟨m,(v23610_mem_residue_box P hP a u R m).mpr ?_,hm⟩
    intro i
    rw [congrFun hm i]
    exact (v116_mem_lattice_box _ _ _).mp hu i
  · intro n _; rfl

/-- Insert the exact equality selector, and regroup all active original
lattice points into finitely many slow and residue classes. No
positivity, cancellation, or injectivity of the Fourier frequencies is
assumed. -/
theorem v23617_finite_assembly {I A B : Type*} [DecidableEq A] [DecidableEq B]
    (L : Finset I) (S : Finset A) (T : Finset B) (slow : I → A) (res : I → B)
    (f : I → ℂ) (hS : ∀ n ∈ L, f n ≠ 0 → slow n ∈ S)
    (hT : ∀ n ∈ L, f n ≠ 0 → res n ∈ T) :
    ∑ n ∈ L, f n =
      ∑ b ∈ S, ∑ a ∈ T, ∑ n ∈ L, if slow n=b ∧ res n=a then f n else 0 := by
  classical
  -- Move the lattice sum past both family sums explicitly.
  have he : (∑ b ∈ S, ∑ a ∈ T, ∑ n ∈ L, if slow n=b ∧ res n=a then f n else 0) =
      ∑ n ∈ L, ∑ a ∈ T, ∑ b ∈ S, if slow n=b ∧ res n=a then f n else 0 := by
    calc
      _ = ∑ a ∈ T, ∑ b ∈ S, ∑ n ∈ L, if slow n=b ∧ res n=a then f n else 0 := Finset.sum_comm
      _ = ∑ a ∈ T, ∑ n ∈ L, ∑ b ∈ S, if slow n=b ∧ res n=a then f n else 0 := by
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  -- Use an explicitly oriented family/lattice exchange to avoid relying
  -- on the simplifier choosing a sum order.
  symm
  rw [he]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hz : f n = 0
  · simp [hz]
  · rw [Finset.sum_eq_single_of_mem (res n) (hT n hn hz)]
    · simp only [and_true]
      rw [Finset.sum_eq_single_of_mem (slow n) (hS n hn hz)]
      · simp
      · intro b _ hne; simp [Ne.symm hne]
    · intro a _ hne; simp [Ne.symm hne]

/-- Restored rational frequency evaluation in the original horizontal
variable, including the slow-variable modes. -/
theorem v23617_frequency_evaluation {d : ℕ} (Ps : Fin d → Fin d → ℝ)
    (p ell : Fin d → ℤ) (P0 P1 : ℝ) (u σ : Fin d → ℝ) :
    (∑ i, σ i*u i) + (∑ i, (p i:ℝ)*v23617MatVec Ps u i/P1) +
      (∑ i, (ell i:ℝ)*u i/P0) =
    ∑ j, (σ j + (∑ i, Ps i j*(p i:ℝ))/P1+(ell j:ℝ)/P0)*u j := by
  unfold v23617MatVec
  have h : (∑ i, (p i:ℝ)*(∑ j, Ps i j*u j)/P1) =
      ∑ j, ((∑ i, Ps i j*(p i:ℝ))/P1)*u j := by
    simp only [Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

/-- Common-denominator frequency height: numerator grows linearly in
Fourier index size, not as a power depending on d. -/
theorem v23617_frequency_height_bound {d : ℕ} (n ell A B P1 P0 : ℤ)
    (b p : Fin d → ℤ) (H T : ℝ) (hH : 1 ≤ H) (hT : 1 ≤ T)
    (hn : |(n:ℝ)| ≤ H) (hA : |(A:ℝ)| ≤ H) (hB : |(B:ℝ)| ≤ H)
    (h0 : |(P0:ℝ)| ≤ H) (h1 : |(P1:ℝ)| ≤ H)
    (hb : ∀ j, |(b j:ℝ)| ≤ H) (hp : ∀ j, |(p j:ℝ)| ≤ T) (he : |(ell:ℝ)| ≤ T) :
    |((n*B*P1*P0+(∑ j, b j*p j)*A*P0+ell*A*B*P1:ℤ):ℝ)| ≤
      ((d:ℝ)+2)*H^4*T := by
  have hH0 : 0 ≤ H := by linarith
  have hT0 : 0 ≤ T := by linarith
  push_cast
  have hs : |∑ j : Fin d, (b j:ℝ)*(p j:ℝ)| ≤ (d:ℝ)*H*T := by
    calc
      _ ≤ ∑ j : Fin d, |(b j:ℝ)*(p j:ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, H*T := by
        apply Finset.sum_le_sum; intro j _; rw [abs_mul]
        exact mul_le_mul (hb j) (hp j) (abs_nonneg _) hH0
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hfirst : |(n:ℝ)*(B:ℝ)*(P1:ℝ)*(P0:ℝ)| ≤ H^4 := by
    simp only [abs_mul]
    calc
      _ ≤ H*H*H*H := mul_le_mul (mul_le_mul (mul_le_mul hn hB (abs_nonneg _) hH0) h1 (abs_nonneg _) (by positivity)) h0 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hmid : |(∑ j : Fin d, (b j:ℝ)*(p j:ℝ))*(A:ℝ)*(P0:ℝ)| ≤ (d:ℝ)*H^3*T := by
    simp only [abs_mul]
    calc
      _ ≤ (d:ℝ)*H*T*H*H := mul_le_mul (mul_le_mul hs hA (abs_nonneg _) (by positivity)) h0 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hlast : |(ell:ℝ)*(A:ℝ)*(B:ℝ)*(P1:ℝ)| ≤ H^3*T := by
    simp only [abs_mul]
    calc
      _ ≤ T*H*H*H := mul_le_mul (mul_le_mul (mul_le_mul he hA (abs_nonneg _) hT0) hB (abs_nonneg _) (by positivity)) h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hHT : H^3 ≤ H^4 := by rw [pow_succ]; nlinarith [mul_nonneg (pow_nonneg hH0 3) (sub_nonneg.mpr hH)]
  have hTT : H^4 ≤ H^4*T := by nlinarith [mul_nonneg (pow_nonneg hH0 4) (sub_nonneg.mpr hT)]
  have hm := mul_le_mul_of_nonneg_right hHT hT0
  have hd := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  have hh := abs_add_le ((n:ℝ)*(B:ℝ)*(P1:ℝ)*(P0:ℝ)) ((∑ j : Fin d, (b j:ℝ)*(p j:ℝ))*(A:ℝ)*(P0:ℝ))
  apply (abs_add_le _ _).trans
  nlinarith

/-- Dimension zero is a singleton lattice sum, not an exceptional
positive-dimensional Fourier construction. -/
theorem v23617_zero_chart (lam β y : ℝ) (χ : (Fin 0 → ℝ) → ℂ) :
    v115Phase (lam*y^2+β*y) * (∑' n : Fin 0 → ℤ, v116HorizontalTerm (fun _ _ => 0) χ 0 n) =
      χ 0 * v115Phase (lam*y^2+β*y) := by
  haveI : Unique (Fin 0 → ℤ) := ⟨⟨0⟩,fun f => Subsingleton.elim _ _⟩
  simp [v116HorizontalTerm,v115_phase_zero,mul_comm]

end OpenAI086

#print axioms OpenAI086.v23617_slow_identity
#print axioms OpenAI086.v23617_slow_catalog
#print axioms OpenAI086.v23617_slow_selector_matrix
#print axioms OpenAI086.v23617_residue_catalog
#print axioms OpenAI086.v23617_residue_card
#print axioms OpenAI086.v23617_residue_reindex
#print axioms OpenAI086.v23617_finite_assembly
#print axioms OpenAI086.v23617_frequency_evaluation
#print axioms OpenAI086.v23617_frequency_height_bound
#print axioms OpenAI086.v23617_zero_chart

namespace OpenAI086
open scoped BigOperators

/-- Exact finite-to-infinite residue-family assembly of the selected
slow lattice terms, with the support box centered at the actual u.
The coefficient f can contain the original chart's phase. -/
theorem v23618_residue_assembly {d P q : ℕ} (hP : 0 < P) (hq : 0 < q)
    (K : Fin d → Fin d → ℤ) (u : Fin d → ℝ) (R B S : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hK : ∀ i j, |(K i j:ℝ)/(q:ℝ)| ≤ B)
    (hs : ∀ i, |v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) u i| ≤ S)
    (f : (Fin d → ℤ) → ℂ)
    (hf : ∀ n, f n ≠ 0 → ∀ i, |u i-(n i:ℝ)| ≤ R) :
    (∑' n, f n) =
      ∑ b ∈ v116LatticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R)),
        ∑ a ∈ v23617Residues d P,
          ∑' m : Fin d → ℤ, if v23617SlowNumerator K (fun i => a i+(P:ℤ)*m i)=b
            then f (fun i => a i+(P:ℤ)*m i) else 0 := by
  classical
  let L := v116LatticeBox u R
  let C := v116LatticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R))
  let T := v23617Residues d P
  have hP' : (0:ℤ) < P := by exact_mod_cast hP
  have hfinite : (∑' n, f n) = ∑ n ∈ L, f n := by
    apply tsum_eq_sum
    intro n hn
    by_contra hz
    exact hn ((v116_mem_lattice_box u R n).mpr (hf n hz))
  rw [hfinite]
  calc
    _ = ∑ b ∈ C, ∑ a ∈ T, ∑ n ∈ L,
          if v23617SlowNumerator K n=b ∧ (fun i => n i%(P:ℤ))=a then f n else 0 :=
      v23617_finite_assembly L C T (v23617SlowNumerator K) (fun n i => n i%(P:ℤ)) f
        (fun n _ hn => v23617_slow_catalog K q hq u n B R S hB hR hS hK hs (hf n hn))
        (fun n _ _ => v23617_residue_catalog hP n)
    _ = _ := by
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a ha
      let g := fun n => if v23617SlowNumerator K n=b then f n else 0
      have ha' : ∀ i, 0 ≤ a i ∧ a i < (P:ℤ) := by
        unfold T v23617Residues at ha
        rw [Fintype.mem_piFinset] at ha
        exact fun i => Finset.mem_Ico.mp (ha i)
      have hfilter : (∑ n ∈ L, if v23617SlowNumerator K n=b ∧ (fun i => n i%(P:ℤ))=a then f n else 0) =
          ∑ n ∈ L.filter (fun n => (fun i => n i%(P:ℤ))=a), g n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro n _
        by_cases h1 : v23617SlowNumerator K n=b <;> by_cases h2 : (fun i => n i%(P:ℤ))=a <;> simp [g,h1,h2]
      rw [hfilter, ← v23617_residue_reindex (P:ℤ) hP' a ha' u R g]
      symm
      apply tsum_eq_sum
      intro m hm
      by_contra hz
      apply hm
      apply (v23610_mem_residue_box (P:ℤ) hP' a u R m).mpr
      apply hf
      intro hf0
      exact hz (by simp [g,hf0])

/-- Two ordinary quadratic atoms separated simultaneously into the
same remaining slots. This is the complete pure-phase subcase, not
progression separation for arbitrary positive-dimensional charts. -/
theorem v237_two_pure_phases (i j a b x t lam μ β γ : ℝ) (hab : a ≠ b) :
    v115Phase (lam*(x+i*t)^2+β*(x+i*t)) * v115Phase (μ*(x+j*t)^2+γ*(x+j*t)) =
      v115Phase ((-(i-b)/(b-a)*lam-(j-b)/(b-a)*μ)*(x+a*t)^2+
        (β*(b-i)/(b-a)+γ*(b-j)/(b-a))*(x+a*t)) *
      v115Phase ((-(a-i)/(b-a)*lam-(a-j)/(b-a)*μ)*(x+b*t)^2+
        (β*(i-a)/(b-a)+γ*(j-a)/(b-a))*(x+b*t)) *
      v115Phase ((lam*(i-a)*(i-b)+μ*(j-a)*(j-b))*t^2) := by
  rw [← v115_phase_add, ← v115_phase_add, ← v115_phase_add]
  congr 1
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp [h] <;> ring

/-- Coefficient mass for the paired finite separated expansions.
This preserves absolute mass even when mode frequencies collide. -/
theorem v237_pair_mass {I J : Type*} (s : Finset I) (t : Finset J)
    (c : I → ℂ) (e : J → ℂ) :
    (∑ i ∈ s, ∑ j ∈ t, ‖c i*e j‖) =
      (∑ i ∈ s, ‖c i‖)*(∑ j ∈ t, ‖e j‖) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  simp only [norm_mul]

end OpenAI086

#print axioms OpenAI086.v23618_residue_assembly
#print axioms OpenAI086.v237_two_pure_phases
#print axioms OpenAI086.v237_pair_mass

namespace OpenAI086
open scoped BigOperators

/-! V236.19–V237.1: restore the actual lattice phases and assemble the
finite residue families. These are uncompiled proof candidates, with
explicit splitting, cutoff and Fourier hypotheses where necessary. -/

section MatrixPhase
variable {d : ℕ}

def v23619Sym (C : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => (C i j+C j i)/2

def v23619Skew (C : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => (C i j-C j i)/2

theorem v23619_bilin_add_left (C : Fin d → Fin d → ℝ) (u v w : Fin d → ℝ) :
    v23616Bilinear C (u+v) w = v23616Bilinear C u w+v23616Bilinear C v w := by
  unfold v23616Bilinear
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem v23619_bilin_add_right (C : Fin d → Fin d → ℝ) (u v w : Fin d → ℝ) :
    v23616Bilinear C u (v+w) = v23616Bilinear C u v+v23616Bilinear C u w := by
  unfold v23616Bilinear
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem v23619_bilin_sub_right (C : Fin d → Fin d → ℝ) (u v w : Fin d → ℝ) :
    v23616Bilinear C u (v-w) = v23616Bilinear C u v-v23616Bilinear C u w := by
  unfold v23616Bilinear
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem v23619_bilin_sub_left (C : Fin d → Fin d → ℝ) (u v w : Fin d → ℝ) :
    v23616Bilinear C (u-v) w = v23616Bilinear C u w-v23616Bilinear C v w := by
  unfold v23616Bilinear
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem v23619_sym_swap (C : Fin d → Fin d → ℝ) (u v : Fin d → ℝ) :
    v23616Bilinear (v23619Sym C) u v = v23616Bilinear (v23619Sym C) v u := by
  unfold v23616Bilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  unfold v23619Sym
  ring

theorem v23619_skew_swap (C : Fin d → Fin d → ℝ) (u v : Fin d → ℝ) :
    v23616Bilinear (v23619Skew C) u v = -v23616Bilinear (v23619Skew C) v u := by
  unfold v23616Bilinear
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro j _
  unfold v23619Skew
  ring

theorem v23619_skew_diag (C : Fin d → Fin d → ℝ) (u : Fin d → ℝ) :
    v23616Bilinear (v23619Skew C) u u = 0 := by
  linarith [v23619_skew_swap C u u]

theorem v23619_sym_skew (C : Fin d → Fin d → ℝ) (u v : Fin d → ℝ) :
    v23616Bilinear C u v = v23616Bilinear (v23619Sym C) u v + v23616Bilinear (v23619Skew C) u v := by
  unfold v23616Bilinear
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  unfold v23619Sym v23619Skew
  ring

/-- Matrix version of the phase restoration identity, on the same
coordinates as the actual Fourier amplitude, not an abstract bilinear
form with an unproved identification. -/
theorem v23619_matrix_phase (C : Fin d → Fin d → ℝ) (u n uf us nf ns : Fin d → ℝ)
    (hu : u=uf+us) (hn : n=nf+ns)
    (hiso : v23616Bilinear (v23619Skew C) uf nf = 0) :
    v23616Bilinear C u (u-n) =
      v23616Bilinear (v23619Sym C) u u/2 + v23616Bilinear (v23619Skew C) uf us -
      v23616Bilinear (v23619Skew C) uf ns +
      v23616Bilinear (v23619Sym C) (u-n) (u-n)/2 +
      v23616Bilinear (v23619Skew C) us (u-n) - v23616Bilinear (v23619Sym C) n n/2 := by
  have hs : v23616Bilinear (v23619Sym C) u (u-n) =
      (v23616Bilinear (v23619Sym C) u u + v23616Bilinear (v23619Sym C) (u-n) (u-n) -
        v23616Bilinear (v23619Sym C) n n)/2 := by
    simp only [v23619_bilin_sub_left,v23619_bilin_sub_right]
    rw [v23619_sym_swap C n u]
    ring
  have ha : v23616Bilinear (v23619Skew C) u (u-n) =
      v23616Bilinear (v23619Skew C) uf us - v23616Bilinear (v23619Skew C) uf ns +
        v23616Bilinear (v23619Skew C) us (u-n) := by
    have hfast : v23616Bilinear (v23619Skew C) uf (u-n) =
        v23616Bilinear (v23619Skew C) uf us - v23616Bilinear (v23619Skew C) uf ns := by
      rw [hu,hn,v23619_bilin_sub_right,v23619_bilin_add_right,v23619_bilin_add_right,
        v23619_skew_diag,hiso]
      ring
    calc
      _ = v23616Bilinear (v23619Skew C) (uf+us) (u-n) := by
        exact congrArg (fun v => v23616Bilinear (v23619Skew C) v (u-n)) hu
      _ = _ := by rw [v23619_bilin_add_left,hfast]
  rw [v23619_sym_skew,hs,ha]
  ring

/-- The residue term really is constant modulo integers on the even
lattice period used in the manuscript. -/
theorem v23619_residue_phase (Cs : Fin d → Fin d → ℝ)
    (K : Fin d → Fin d → ℤ) (P : ℕ) (a m : Fin d → ℤ)
    (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*Cs i j) :
    v115Phase (-v23616Bilinear Cs (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))
      (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))/2) =
    v115Phase (-v23616Bilinear Cs (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2) := by
  obtain ⟨z,hz⟩ := v2132_residue_quadratic Cs K P a m hK
  have hdiff : v23616Bilinear Cs (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))
      (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))/2 -
      v23616Bilinear Cs (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2 = (z:ℝ) := by
    unfold v23616Bilinear
    push_cast
    exact hz
  rw [show -v23616Bilinear Cs (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))
      (fun i => ((a i+2*(P:ℤ)*m i:ℤ):ℝ))/2 =
      -v23616Bilinear Cs (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2-(z:ℝ) by linarith]
  exact v115_phase_period _ _

end MatrixPhase

/-- Restore the outer phase from a genuine matrix splitting, including
its ordinary quadratic and fixed residue factors. -/
theorem v23619_restore_term {d : ℕ} (C : Fin d → Fin d → ℝ)
    (u n uf us nf ns : Fin d → ℝ) (base residue : ℝ)
    (hu : u=uf+us) (hn : n=nf+ns)
    (hiso : v23616Bilinear (v23619Skew C) uf nf = 0)
    (hres : v115Phase (-v23616Bilinear (v23619Sym C) n n/2) = v115Phase residue) :
    v115Phase (base+v23616Bilinear C u (u-n)) =
      v115Phase (base+v23616Bilinear (v23619Sym C) u u/2+v23616Bilinear (v23619Skew C) uf us) *
      v115Phase (-v23616Bilinear (v23619Skew C) uf ns) *
      v115Phase residue *
      v115Phase (v23616Bilinear (v23619Sym C) (u-n) (u-n)/2+v23616Bilinear (v23619Skew C) us (u-n)) := by
  rw [v23619_matrix_phase C u n uf us nf ns hu hn hiso]
  rw [← hres]
  rw [← v115_phase_add, ← v115_phase_add, ← v115_phase_add]
  congr 1
  ring

/-- Actual original lattice sum after regrouping the selected terms and
restoring the phase of each family. This theorem uses the exact residue
catalog, not an assumed enumeration of active lattice points. -/
theorem v23619_global_restore {d P q : ℕ} (hP : 0 < P) (hq : 0 < q)
    (K : Fin d → Fin d → ℤ) (u : Fin d → ℝ) (R B S : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hK : ∀ i j, |(K i j:ℝ)/(q:ℝ)| ≤ B)
    (hs : ∀ i, |v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) u i| ≤ S)
    (f : (Fin d → ℤ) → ℂ) (hf : ∀ n, f n ≠ 0 → ∀ i, |u i-(n i:ℝ)| ≤ R)
    (outer : ℂ) (factor : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (F : (Fin d → ℤ) → (Fin d → ℝ) → (Fin d → ℝ) → ℂ)
    (hrestore : ∀ b a m : Fin d → ℤ,
      (if v23617SlowNumerator K (fun i => a i+(P:ℤ)*m i)=b then f (fun i => a i+(P:ℤ)*m i) else 0) =
      outer*factor b a*F b (v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) u)
        (fun i => u i-((a i+(P:ℤ)*m i:ℤ):ℝ))) :
    (∑' n, f n) = outer *
      ∑ b ∈ v116LatticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R)),
        ∑ a ∈ v23617Residues d P, factor b a *
          v2361Periodization (P:ℤ) a (F b) (v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) u) u := by
  rw [v23618_residue_assembly hP hq K u R B S hR hB hS hK hs f hf]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  unfold v2361Periodization
  rw [← mul_assoc, ← tsum_mul_left]
  exact tsum_congr (hrestore b a)

/-- Quantitative count of the actual residue and slow families. -/
theorem v23619_family_count {d P q : ℕ} (R B S : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hS : 0 ≤ S) :
    ((v116LatticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R))).card:ℝ) *
      ((v23617Residues d P).card:ℝ) ≤
      (2*(q:ℝ)*(S+(d:ℝ)*B*R)+1)^d*(P:ℝ)^d := by
  rw [v23617_residue_card, Nat.cast_pow]
  have h := v116_lattice_box_card (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R)) (by positivity)
  have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (P:ℝ)^d)
  have he : 2*((q:ℝ)*(S+(d:ℝ)*B*R))+1 = 2*(q:ℝ)*(S+(d:ℝ)*B*R)+1 := by ring
  rw [← he]
  exact h'

/-- A finite sum of actual convergent Fourier expansions, with every
unimodular restored phase absorbed into the modes. -/
theorem v23619_finite_fourier_assembly {I J : Type*} (s : Finset I)
    (a : I → J → ℂ) (phase : I → J → ℂ) (outer : I → ℂ) (F : I → ℂ)
    (h : ∀ i ∈ s, (∑' j, a i j*phase i j)=F i) :
    (∑ i ∈ s, outer i*F i) = ∑ i ∈ s, ∑' j, outer i*(a i j*phase i j) := by
  apply Finset.sum_congr rfl; intro i hi
  rw [tsum_mul_left,h i hi]

/-- Uniform coefficient envelope over actual finite families, with
no injectivity assumption on restored frequency keys. -/
theorem v23619_pool_finite {I J K : Type*} [DecidableEq K]
    (s : Finset I) (t : Finset J) (keys : Finset K) (key : I → J → K)
    (b : I → J → ℝ) (M : ℝ)
    (hkey : ∀ i ∈ s, ∀ j ∈ t, key i j ∈ keys)
    (h : ∀ i ∈ s, ∑ j ∈ t, b i j ≤ M) :
    ∑ k ∈ keys, ∑ i ∈ s, ∑ j ∈ t, (if key i j=k then b i j else 0) ≤ (s.card:ℝ)*M := by
  classical
  have he : (∑ k ∈ keys, ∑ i ∈ s, ∑ j ∈ t, if key i j=k then b i j else 0) =
      ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ keys, if key i j=k then b i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    exact Finset.sum_comm
  rw [he]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, b i j := by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.sum_eq_single_of_mem (key i j) (hkey i hi j hj)]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
    _ ≤ ∑ _i ∈ s, M := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

/-- Positive-dimensional horizontal phase separation: sum the exact
coordinate identities over the actual chart matrix. -/
theorem v2371_matrix_separation {d : ℕ} (C : Fin d → Fin d → ℝ)
    (θ w v ki kb : Fin d → ℝ) (i a b x t : ℝ) (hab : a ≠ b) :
    v23616Bilinear C (fun j => θ j*(x+i*t)) (fun j => w j+(i-a)*v j+ki j) +
      (i-b)/(b-a)*v23616Bilinear C (fun j => θ j*(x+a*t)) w +
      (a-i)/(b-a)*v23616Bilinear C (fun j => θ j*(x+b*t)) (fun j => w j+(b-a)*v j+kb j) =
      (i-a)*(i-b)*v23616Bilinear C (fun j => θ j*t) v +
      v23616Bilinear C (fun j => θ j*(x+i*t)) ki +
      (a-i)/(b-a)*v23616Bilinear C (fun j => θ j*(x+b*t)) kb := by
  unfold v23616Bilinear
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  have h := v2363_horizontal_separation i a b x t (θ j*C j k) (w k) (v k) 0 (kb k) (ki k) hab
  simp only [add_zero,mul_zero] at h
  convert h using 1 <;> ring

/-- The integer lift discrepancy is bounded uniformly in the original
horizontal frequency and the real progression coordinates. -/
theorem v2371_lift_bound (j a : ℤ) (dj da dt : ℝ) (k : ℤ)
    (Rj Ra Rt : ℝ) (hj : |dj| ≤ Rj) (ha : |da| ≤ Ra) (ht : |dt| ≤ Rt)
    (hk : (k:ℝ)=dj-da-((j-a:ℤ):ℝ)*dt) :
    |(k:ℝ)| ≤ Rj+Ra+|((j-a:ℤ):ℝ)|*Rt := by
  rw [hk]
  calc
    _ ≤ |dj-da|+|((j-a:ℤ):ℝ)*dt| := v24_abs_sub_le _ _
    _ ≤ (|dj|+|da|)+|((j-a:ℤ):ℝ)|*|dt| := by rw [abs_mul]; exact add_le_add_left (v24_abs_sub_le _ _) _
    _ ≤ _ := add_le_add (add_le_add hj ha) (mul_le_mul_of_nonneg_left ht (abs_nonneg _))

/-- The residual linear modulation is separated with no restriction on
its size, a key feature of Lemma 4.5. -/
theorem v2371_linear_phase (a b x t p q : ℝ) (hab : a ≠ b) :
    v115Phase (p*x+q*t) = v115Phase (((b*p-q)/(b-a))*(x+a*t))*
      v115Phase (((q-a*p)/(b-a))*(x+b*t)) := by
  rw [← v115_phase_add, ← v2363_linear_separation a b x t p q hab]

end OpenAI086

#print axioms OpenAI086.v23619_matrix_phase
#print axioms OpenAI086.v23619_residue_phase
#print axioms OpenAI086.v23619_restore_term
#print axioms OpenAI086.v23619_global_restore
#print axioms OpenAI086.v23619_family_count
#print axioms OpenAI086.v23619_finite_fourier_assembly
#print axioms OpenAI086.v23619_pool_finite
#print axioms OpenAI086.v2371_matrix_separation
#print axioms OpenAI086.v2371_lift_bound
#print axioms OpenAI086.v2371_linear_phase

namespace OpenAI086
open scoped BigOperators

/-- Identify the actual matrix action on integral coordinates with the
slow numerator. -/
theorem v23619_slow_eval {d : ℕ} (K : Fin d → Fin d → ℤ) (q : ℕ) (n : Fin d → ℤ) :
    v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) (fun i => (n i:ℝ)) =
      fun i => (v23617SlowNumerator K n i:ℝ)/(q:ℝ) := by
  funext i
  unfold v23617MatVec v23617SlowNumerator
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Concrete assembly of the chart on the slow box. The cutoff selector
and the residue phase are discharged using earlier theorems. The
remaining structural premise is isotropy of the fast projection. -/
theorem v23619_actual_restore {d P q : ℕ} (hP : 0 < P) (hq : 0 < q)
    (C : Fin d → Fin d → ℝ) (K L : Fin d → Fin d → ℤ)
    (hL : ∀ i j, (L i j:ℝ) = (P:ℝ)*v23619Sym C i j)
    (u : Fin d → ℝ) (base R B S : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (χ η E : (Fin d → ℝ) → ℂ)
    (hχ : ∀ w, χ w ≠ 0 → ∀ i, |w i| ≤ R)
    (hE0 : E 0 = 1)
    (hE : ∀ w, (∃ i, 1/(3*(q:ℝ)) ≤ |w i|) → E w = 0)
    (hK : ∀ i j, |(K i j:ℝ)/(q:ℝ)| ≤ B)
    (hs : ∀ i, |v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) u i| ≤ S)
    (hη : η (v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) u) = 1)
    (hiso : ∀ n : Fin d → ℤ,
      v23616Bilinear (v23619Skew C)
        (u-v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) u)
        ((fun i => (n i:ℝ))-v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) (fun i => (n i:ℝ))) = 0) :
    let Ps := fun i j => (K i j:ℝ)/(q:ℝ)
    let s := v23617MatVec Ps u
    let uf := u-s
    let outer := v115Phase (base+v23616Bilinear (v23619Sym C) u u/2+v23616Bilinear (v23619Skew C) uf s)
    (∑' n : Fin d → ℤ, χ (u-(fun i => (n i:ℝ))) *
      v115Phase (base+v23616Bilinear C u (u-(fun i => (n i:ℝ))))) =
      outer * ∑ b ∈ v116LatticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*B*R)),
        ∑ a ∈ v23617Residues d (2*P),
          (v115Phase (-v23616Bilinear (v23619Skew C) uf (fun i => (b i:ℝ)/(q:ℝ))) *
            v115Phase (-v23616Bilinear (v23619Sym C) (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2)) *
          v2361Periodization ((2*P:ℕ):ℤ) a
            (v23610ChartAmplitude (v23619Sym C) (v23619Skew C) Ps (fun i => (b i:ℝ)/(q:ℝ)) χ η E) s u := by
  dsimp only
  let Ps : Fin d → Fin d → ℝ := fun i j => (K i j:ℝ)/(q:ℝ)
  let s := v23617MatVec Ps u
  let uf := u-s
  let f : (Fin d → ℤ) → ℂ := fun n => χ (u-(fun i => (n i:ℝ))) *
      v115Phase (base+v23616Bilinear C u (u-(fun i => (n i:ℝ))))
  let outer := v115Phase (base+v23616Bilinear (v23619Sym C) u u/2+v23616Bilinear (v23619Skew C) uf s)
  let factor : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun b a =>
    v115Phase (-v23616Bilinear (v23619Skew C) uf (fun i => (b i:ℝ)/(q:ℝ))) *
      v115Phase (-v23616Bilinear (v23619Sym C) (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2)
  let F := fun b : Fin d → ℤ => v23610ChartAmplitude (v23619Sym C) (v23619Skew C) Ps
    (fun i => (b i:ℝ)/(q:ℝ)) χ η E
  have hf : ∀ n, f n ≠ 0 → ∀ i, |u i-(n i:ℝ)| ≤ R := by
    intro n hn i
    apply hχ _ _ i
    intro hz
    exact hn (by simp [f,hz])
  apply v23619_global_restore (P:=2*P) (by omega) hq K u R B S hR hB hS hK hs f hf outer factor F
  intro b a m
  let n : Fin d → ℤ := fun i => a i+((2*P:ℕ):ℤ)*m i
  let nr : Fin d → ℝ := fun i => (n i:ℝ)
  let ns := v23617MatVec Ps nr
  let nf := nr-ns
  have hsel := v23617_slow_selector_matrix K q hq E hE0 hE u n b
  dsimp only at hsel
  have hselector : E (fun i => s i - (∑ j, Ps i j*(u j-nr j)) - (b i:ℝ)/(q:ℝ)) =
      if v23617SlowNumerator K n=b then 1 else 0 := hsel
  change (if v23617SlowNumerator K n=b then f n else 0) = outer*factor b a*F b s (u-nr)
  by_cases hnb : v23617SlowNumerator K n=b
  · rw [if_pos hnb]
    have hns : ns = fun i => (b i:ℝ)/(q:ℝ) := by
      dsimp [ns,Ps,nr]
      rw [v23619_slow_eval,hnb]
    have hres : v115Phase (-v23616Bilinear (v23619Sym C) nr nr/2) =
      v115Phase (-v23616Bilinear (v23619Sym C) (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2) := by
      simpa [nr,n,Nat.cast_mul] using v23619_residue_phase (v23619Sym C) L P a m hL
    have hphase := v23619_restore_term C u nr uf s nf ns base
      (-v23616Bilinear (v23619Sym C) (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2)
      (by simp [uf]) (by simp [nf]) (hiso n) hres
    rw [hns] at hphase
    have hη' : η s = 1 := hη
    have hsel' : E (fun i => s i - (∑ j, Ps i j*(u j-nr j)) - (b i:ℝ)/(q:ℝ)) = 1 := by
      simpa [hnb] using hselector
    dsimp only [f, F, v23610ChartAmplitude, outer, factor]
    simp only [Pi.sub_apply] at hphase hsel' ⊢
    rw [hη', hsel',hphase]
    simp only [one_mul,mul_one]
    unfold v23616Bilinear
    ring
  · rw [if_neg hnb]
    have hz : E (fun i => s i - (∑ j, Ps i j*(u j-nr j)) - (b i:ℝ)/(q:ℝ)) = 0 := by
      simpa [hnb] using hselector
    dsimp only [F,v23610ChartAmplitude]
    simp only [Pi.sub_apply]
    rw [hz]
    simp

end OpenAI086

#print axioms OpenAI086.v23619_slow_eval
#print axioms OpenAI086.v23619_actual_restore

namespace OpenAI086
open scoped BigOperators

/-- The discrepancy catalog for the two lifted progression coordinates
is an actual finite integer box, independent of x,t and θ. -/
theorem v2371_lift_catalog {d : ℕ} (θ : Fin d → ℝ) (x t : ℝ)
    (j a : ℤ) (mj ma mt : Fin d → ℤ) (Rj Ra Rt : ℝ)
    (hj : ∀ i, |θ i*(x+(j:ℝ)*t)-(mj i:ℝ)| ≤ Rj)
    (ha : ∀ i, |θ i*(x+(a:ℝ)*t)-(ma i:ℝ)| ≤ Ra)
    (ht : ∀ i, |θ i*t-(mt i:ℝ)| ≤ Rt) :
    (fun i => ma i-mj i+(j-a)*mt i) ∈
      v116LatticeBox (0 : Fin d → ℝ) (Rj+Ra+|((j-a:ℤ):ℝ)|*Rt) := by
  apply (v116_mem_lattice_box _ _ _).mpr
  intro i
  simp only [Pi.zero_apply, zero_sub, abs_neg]
  exact v2371_lift_bound j a _ _ _ _ Rj Ra Rt (hj i) (ha i) (ht i)
    ((v2132_progression_lift θ x t j a mj ma mt i).symm)

/-- Inserting the equality cutoff on a genuine integer discrepancy
recovers the corresponding coefficient exactly, with no approximation. -/
theorem v2371_selector_sum {d : ℕ} (K : Finset (Fin d → ℤ)) (k : Fin d → ℤ)
    (hk : k ∈ K) (E : (Fin d → ℝ) → ℂ) (hE0 : E 0 = 1)
    (hE : ∀ w, (∃ i, (1:ℝ)/3 ≤ |w i|) → E w = 0)
    (f : (Fin d → ℤ) → ℂ) :
    ∑ b ∈ K, E (fun i => (k i:ℝ)-(b i:ℝ))*f b = f k := by
  classical
  have he (b : Fin d → ℤ) : E (fun i => (k i:ℝ)-(b i:ℝ)) = if k=b then 1 else 0 := by
    simpa using v2132_equality_cutoff 1 (by decide) E hE0 (by simpa using hE) k b
  calc
    _ = E (fun i => (k i:ℝ)-(k i:ℝ))*f k := by
      apply Finset.sum_eq_single_of_mem k hk
      intro b _ hne
      rw [he,if_neg (Ne.symm hne),zero_mul]
    _ = _ := by rw [he,if_pos rfl,one_mul]

/-- The phase associated with a Fourier index in a separated amplitude
is a product of three independent factors. This uses the same three
real lifts as the original progression, not an approximation. -/
theorem v2371_fourier_factor {d : ℕ} (p q r : Fin d → ℤ)
    (a b c : Fin d → ℝ) (P : ℝ) :
    v115Phase ((∑ j, (p j:ℝ)*a j/P)+(∑ j, (q j:ℝ)*b j/P)+(∑ j, (r j:ℝ)*c j/P)) =
      v115Phase (∑ j, (p j:ℝ)*a j/P)*v115Phase (∑ j, (q j:ℝ)*b j/P)*
      v115Phase (∑ j, (r j:ℝ)*c j/P) := by
  rw [v115_phase_add,v115_phase_add]

/-- Product of independent finite lattice sums, the final reordering
used after a single Fourier term has split into three factors. -/
theorem v2371_three_lattice_sums {I J K : Type*}
    (s : Finset I) (t : Finset J) (u : Finset K)
    (A : I → ℂ) (B : J → ℂ) (C : K → ℂ) :
    (∑ i ∈ s, A i)*(∑ j ∈ t, B j)*(∑ k ∈ u, C k) =
      ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, A i*B j*C k := by
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum]

/-- Pure linear modulation in the single-scale kernel (Lemma 4.6).
There is no bound on γ; only the curvature needs a quantitative bound. -/
theorem v2372_kernel_linear_split (ya yb a b γ : ℝ) (hab : a ≠ b) :
    v115Phase (γ*(yb-ya)/(b-a)) =
      v115Phase (-γ*ya/(b-a))*v115Phase (γ*yb/(b-a)) := by
  rw [← v115_phase_add]
  congr 1
  ring

/-- Uniform error after restoring bounded multipliers. This is the
pointwise error estimate for the separated approximation of Lemma 4.6. -/
theorem v2372_bounded_multiplier_error (A B z w : ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (h : ‖z-w‖ ≤ ε) :
    ‖A*B*z-A*B*w‖ ≤ ε := by
  rw [← mul_sub, norm_mul, norm_mul]
  have hab : ‖A‖*‖B‖ ≤ 1 := by
    simpa using mul_le_mul hA hB (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  calc
    _ ≤ (‖A‖*‖B‖)*ε := mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hab hε

end OpenAI086

#print axioms OpenAI086.v2371_lift_catalog
#print axioms OpenAI086.v2371_selector_sum
#print axioms OpenAI086.v2371_fourier_factor
#print axioms OpenAI086.v2371_three_lattice_sums
#print axioms OpenAI086.v2372_kernel_linear_split
#print axioms OpenAI086.v2372_bounded_multiplier_error

namespace OpenAI086
open scoped BigOperators

/-! V236.20: one fixed Fourier family per residue, chosen before the
point of evaluation. The following bridge uses the actual chart
reconstruction and restoration candidates, not a new Fourier hypothesis.
The existence of quantitative cutoff functions, normalization of the
coordinate embeddings, and global quasipolynomial bookkeeping remain
separate obligations. -/
theorem v23620_global_chart_fourier {d D P q : ℕ} (l r : Fin d → Fin (D+1))
    (hP : 0 < P) (hq : 0 < q) (P1 : ℤ) (hP1 : 0 < P1)
    (C : Fin d → Fin d → ℝ) (K L : Fin d → Fin d → ℤ)
    (hL : ∀ i j, (L i j:ℝ) = (P:ℝ)*v23619Sym C i j)
    (χ η E : (Fin d → ℝ) → ℂ) (H M : ℝ) (hH : 1 ≤ H) (hM : 1 ≤ M) (g : ℕ)
    (hχ : ∀ n : ℕ, ContDiff ℝ n χ) (hη : ∀ n : ℕ, ContDiff ℝ n η)
    (hE : ∀ n : ℕ, ContDiff ℝ n E)
    (hχG : V23616MixedBound χ (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hηG : V23616MixedBound η (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hEG : V23616MixedBound E (fun p => H^(g*(p+1))*((p+1:ℕ):ℝ)^(g*(p+1))))
    (hCs : ∀ i j, |v23619Sym C i j| ≤ M) (hCa : ∀ i j, |v23619Skew C i j| ≤ M)
    (hPs : ∀ i j, |(K i j:ℝ)/(q:ℝ)| ≤ M)
    (hperiod0 : (((2*P:ℕ):ℤ):ℝ) ≤ M) (hperiod1 : (P1:ℝ) ≤ M)
    (R0 R1 S : ℝ) (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1) (hS : 0 ≤ S)
    (hSM : S ≤ R1) (hRM0 : R0 ≤ M) (hRM1 : R1 ≤ M)
    (hsmall : 2*R1 < (P1:ℝ))
    (hsupp : ∀ y, η y ≠ 0 → ∀ i, |y i| ≤ R1)
    (hwsupp : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ R0)
    (hηone : ∀ y, (∀ i, |y i| ≤ S) → η y = 1)
    (hE0 : E 0 = 1) (hEcut : ∀ w, (∃ i, 1/(3*(q:ℝ)) ≤ |w i|) → E w = 0)
    (X : (Fin d → ℝ) → Fin (D+1) → ℝ)
    (hXl : ∀ u i, (P1:ℝ)*X u (l i) = v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) u i)
    (hXr : ∀ u i, (((2*P:ℕ):ℤ):ℝ)*X u (r i) = u i)
    (hiso : ∀ u : Fin d → ℝ, ∀ n : Fin d → ℤ,
      v23616Bilinear (v23619Skew C)
        (u-v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) u)
        ((fun i => (n i:ℝ))-v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) (fun i => (n i:ℝ))) = 0) :
    let P0 := ((2*P:ℕ):ℤ)
    let Ps := fun i j => (K i j:ℝ)/(q:ℝ)
    let lat := (2*(R1/(P1:ℝ))+1)^d*(2*(R0/(P0:ℝ))+1)^d
    let B := v23616Budget d g H M
    let Kq := fun k : ℕ => (5:ℝ)^(D+1)*(lat*B 0+lat*B (D+1+k)*2^(D+1+k))
    ∃ f : (Fin d → ℤ) → (Fin d → ℤ) → C(UnitAddTorus (Fin (D+1)), ℂ),
      (∀ b a k n, ∑ v : V2367Shell (D+1) n, ‖UnitAddTorus.mFourierCoeff (f b a) v.1‖ ≤ Kq k/((2:ℝ)^n)^k) ∧
      (∀ b a, Summable (fun v : Fin (D+1) → ℤ => ‖UnitAddTorus.mFourierCoeff (f b a) v‖)) ∧
      (∀ b a, (∑' v : Fin (D+1) → ℤ, ‖UnitAddTorus.mFourierCoeff (f b a) v‖) ≤ 2*Kq 1) ∧
      (∀ u : Fin d → ℝ, ∀ base : ℝ, (∀ i, |v23617MatVec Ps u i| ≤ S) →
        let s := v23617MatVec Ps u
        let uf := u-s
        (∑' n : Fin d → ℤ, χ (u-(fun i => (n i:ℝ))) *
          v115Phase (base+v23616Bilinear C u (u-(fun i => (n i:ℝ))))) =
          v115Phase (base+v23616Bilinear (v23619Sym C) u u/2+v23616Bilinear (v23619Skew C) uf s) *
          ∑ b ∈ v116LatticeBox (0 : Fin d → ℝ) ((q:ℝ)*(S+(d:ℝ)*M*R0)),
            ∑ a ∈ v23617Residues d (2*P),
              (v115Phase (-v23616Bilinear (v23619Skew C) uf (fun i => (b i:ℝ)/(q:ℝ))) *
                v115Phase (-v23616Bilinear (v23619Sym C) (fun i => (a i:ℝ)) (fun i => (a i:ℝ))/2)) *
              (∑' v : Fin (D+1) → ℤ, UnitAddTorus.mFourierCoeff (f b a) v *
                ∏ j, v115Phase ((v j:ℝ)*X u j))) := by
  dsimp only
  have hP0 : (0:ℤ) < ((2*P:ℕ):ℤ) := by exact_mod_cast (show 0 < 2*P by omega)
  have hfamily := fun (b a : Fin d → ℤ) =>
    v23616_actual_chart_fourier l r ((2*P:ℕ):ℤ) P1 hP0 hP1 a
      (v23619Sym C) (v23619Skew C) (fun i j => (K i j:ℝ)/(q:ℝ))
      (fun i => (b i:ℝ)/(q:ℝ)) χ η E H M hH hM g hχ hη hE hχG hηG hEG
      hCs hCa hPs hperiod0 hperiod1 R0 R1 hR0 hR1 hRM0 hRM1 hsupp hwsupp
  choose f hf using hfamily
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro b a k n; exact (hf b a).2.1 k n
  · intro b a; exact (hf b a).2.2.1
  · intro b a; exact (hf b a).2.2.2.1
  · intro u base hu
    dsimp only
    rw [v23619_actual_restore hP hq C K L hL u base R0 M S hR0 (by linarith) hS
      χ η E hwsupp hE0 hEcut hPs hu (hηone _ hu) (hiso u)]
    dsimp only
    congr 1
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a _
    congr 1
    have hs : ∀ i, |(P1:ℝ)*X u (l i)| ≤ R1 := by
      intro i; rw [hXl]; exact (hu i).trans hSM
    have hrec := (hf b a).2.2.2.2.2 (X u) hsmall hs
    have hslow : (fun i => (P1:ℝ)*X u (l i)) = v23617MatVec (fun i j => (K i j:ℝ)/(q:ℝ)) u := by
      funext i; exact hXl u i
    have hfast : (fun i => (((2*P:ℕ):ℤ):ℝ)*X u (r i)) = u := by
      funext i; exact hXr u i
    rw [hslow,hfast] at hrec
    exact hrec.symm

/-- Uniform shell mass over a finite set of projections/residue families.
No collisions are discarded: every term is counted once before pooling. -/
theorem v23620_family_shell_mass {I : Type*} (s : Finset I) (D n k : ℕ)
    (c : I → (Fin D → ℤ) → ℂ) (K : ℝ)
    (h : ∀ i ∈ s, ∑ v : V2367Shell D n, ‖c i v.1‖ ≤ K/((2:ℝ)^n)^k) :
    ∑ i ∈ s, ∑ v : V2367Shell D n, ‖c i v.1‖ ≤ (s.card:ℝ)*K/((2:ℝ)^n)^k := by
  calc
    _ ≤ ∑ _i ∈ s, K/((2:ℝ)^n)^k := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]; ring

end OpenAI086

#print axioms OpenAI086.v23620_global_chart_fourier
#print axioms OpenAI086.v23620_family_shell_mass

namespace OpenAI086
open scoped BigOperators

/-- Uniform approximation of the whole restored family: actual torus
Fourier coefficients, arbitrary pullback and all unimodular phases.
This composes individual tail estimates before taking a supremum. -/
theorem v23620_family_truncation {I d X : Type*} [Fintype d]
    (s : Finset I) (F : I → C(UnitAddTorus d, ℂ)) (t : Finset (d → ℤ))
    (u : X → UnitAddTorus d) (w : I → X → ℂ) (x : X) (ε : ℝ)
    (hs : ∀ i ∈ s, Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff (F i) n‖))
    (hw : ∀ i ∈ s, ‖w i x‖ ≤ 1)
    (ht : ∀ i ∈ s, (∑' n : {n : d → ℤ // n ∉ t}, ‖UnitAddTorus.mFourierCoeff (F i) n.1‖) ≤ ε) :
    ‖(∑ i ∈ s, w i x*F i (u x)) -
      ∑ i ∈ s, w i x*(∑ n ∈ t, UnitAddTorus.mFourierCoeff (F i) n • UnitAddTorus.mFourier n (u x))‖ ≤
      (s.card:ℝ)*ε := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ‖w i x*F i (u x) - w i x*(∑ n ∈ t,
        UnitAddTorus.mFourierCoeff (F i) n • UnitAddTorus.mFourier n (u x))‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, ε := by
      apply Finset.sum_le_sum; intro i hi
      rw [← mul_sub,norm_mul]
      have hb := (v2364_chart_pullback_tail (F i) (hs i hi) t u x).trans (ht i hi)
      calc
        _ ≤ 1*‖F i (u x) - ∑ n ∈ t, UnitAddTorus.mFourierCoeff (F i) n • UnitAddTorus.mFourier n (u x)‖ :=
          mul_le_mul_of_nonneg_right (hw i hi) (norm_nonneg _)
        _ ≤ ε := by simpa using hb
    _ = _ := by simp [nsmul_eq_mul]

/-- Product error when combining two separated expansions; the bound
uses their original supremum norms and both approximation errors. -/
theorem v2373_product_approx (a b A B : ℂ) (ε δ : ℝ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hA : ‖a-A‖ ≤ ε) (hB : ‖b-B‖ ≤ δ) :
    ‖a*b-A*B‖ ≤ ε+δ+ε*δ := by
  have hA' : ‖A‖ ≤ 1+ε := by
    calc
      _ = ‖a+(A-a)‖ := by congr 1 <;> ring
      _ ≤ ‖a‖+‖A-a‖ := norm_add_le _ _
      _ ≤ 1+ε := add_le_add ha (by simpa only [norm_sub_rev] using hA)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hB
  rw [show a*b-A*B = (a-A)*b+A*(b-B) by ring]
  calc
    _ ≤ ‖(a-A)*b‖+‖A*(b-B)‖ := norm_add_le _ _
    _ = ‖a-A‖*‖b‖+‖A‖*‖b-B‖ := by simp only [norm_mul]
    _ ≤ ε*1+(1+ε)*δ := add_le_add
      (mul_le_mul hA hb (norm_nonneg _) ((norm_nonneg _).trans hA))
      (mul_le_mul hA' hB (norm_nonneg _) (by linarith [(norm_nonneg (a-A)).trans hA]))
    _ = _ := by ring

end OpenAI086

#print axioms OpenAI086.v23620_family_truncation
#print axioms OpenAI086.v2373_product_approx
