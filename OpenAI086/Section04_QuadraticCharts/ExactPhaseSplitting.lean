import OpenAI086.Section04_QuadraticCharts.PolarProjector
import OpenAI086.PaperProofs.PaperProgressionSeparationAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Bounds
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
  have ht := abs_add (u0 i-u i) (u i-(n i:ℝ))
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
theorem v2363_pure_phase_product (i a b x t λ β : ℝ) (hab : a ≠ b) :
    v115Phase (λ*(x+i*t)^2+β*(x+i*t)) =
      v115Phase (-(i-b)/(b-a)*λ*(x+a*t)^2+β*(b-i)/(b-a)*(x+a*t)) *
      v115Phase (-(a-i)/(b-a)*λ*(x+b*t)^2+β*(i-a)/(b-a)*(x+b*t)) *
      v115Phase (λ*(i-a)*(i-b)*t^2) := by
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
    (summable_of_norm_bounded _ h (fun _ => le_rfl))

/-- Pointwise reconstruction after evaluation on any torus point, not
an assumed equality of a chart and a proposed Fourier series. -/
theorem v2364_torus_pointwise {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff f n‖))
    (x : UnitAddTorus d) :
    (∑' n : d → ℤ, UnitAddTorus.mFourierCoeff f n • UnitAddTorus.mFourier n x) = f x := by
  exact (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (summable_of_norm_bounded _ h (fun _ => le_rfl)) x).tsum_eq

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
      _ ≤ |2*a*x| + |b| := abs_add _ _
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
