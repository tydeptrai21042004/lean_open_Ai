import OpenAI086.Section04_QuadraticCharts.LatticeSupport
import OpenAI086.Section04_QuadraticCharts.ReturnThreshold

/-! V213: denominator-cleared return directions and the integer
obstruction of Lemma 4.3, pp.17–18. The Fourier threshold is uniform;
geometry-of-numbers transference and rational projector height estimates
are not asserted here. -/
noncomputable section
namespace OpenAI086
open scoped BigOperators

/-- Actual return modulo P Z^d, using M+1 sampled points. The residual
is bounded coordinatewise; the horizontal frequencies are unrestricted. -/
theorem v213_scaled_torus_return {d : ℕ} (v : Fin d → ℝ) (P q M : ℕ)
    (hP : 0 < P) (hq : 0 < q) (hM : q^d ≤ M) (b : ℝ) (hb : 0 < b) :
    ∃ t : ℝ, ∃ n : Fin d → ℤ, b/(M:ℝ) ≤ t ∧ t ≤ b ∧
      ∀ i, |t*v i-(P:ℝ)*(n i:ℝ)| ≤ (P:ℝ)/(q:ℝ) := by
  obtain ⟨t,n,ht,hb',hn⟩ := v112_sampled_torus_return
    (fun i => v i/(P:ℝ)) q M hq hM b hb
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  refine ⟨t,n,ht,hb',?_⟩
  intro i
  have he : t*v i-(P:ℝ)*(n i:ℝ) =
      (P:ℝ)*(t*(v i/(P:ℝ))-(n i:ℝ)) := by
    field_simp [hPr.ne'] <;> ring
  rw [he,abs_mul,abs_of_pos hPr]
  calc
    _ ≤ (P:ℝ)*(1/(q:ℝ)) := mul_le_mul_of_nonneg_left (hn i) hPr.le
    _ = _ := by ring

/-- For a prescribed residual b/4, the torus sample count can be chosen
explicitly from the positive integer ceiling of 4/b. -/
theorem v213_small_coordinate_return {d : ℕ} (v : Fin d → ℝ) (P : ℕ)
    (hP : 0 < P) (b : ℝ) (hb : 0 < b) :
    ∃ q M : ℕ, M = q^d ∧ 0 < q ∧ (q:ℝ) ≤ 4/b+2 ∧
      ∃ t : ℝ, ∃ n : Fin d → ℤ, b/(M:ℝ) ≤ t ∧ t ≤ b ∧
        ∀ i, |t*v i-(P:ℝ)*(n i:ℝ)| ≤ (P:ℝ)*b/4 := by
  let q := ⌈4/b⌉₊ + 1
  have hq : 0 < q := by dsimp [q]; omega
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hceil : 4/b ≤ (⌈4/b⌉₊:ℝ) := Nat.le_ceil _
  have hceil' : (⌈4/b⌉₊:ℝ) < 4/b+1 := Nat.ceil_lt_add_one (by positivity)
  have hqlo : 4/b ≤ (q:ℝ) := by dsimp [q]; push_cast; linarith
  have hqhi : (q:ℝ) ≤ 4/b+2 := by dsimp [q]; push_cast; linarith
  obtain ⟨t,n,ht,ht',hn⟩ := v213_scaled_torus_return v P q (q^d) hP hq le_rfl b hb
  refine ⟨q,q^d,rfl,hq,hqhi,t,n,ht,ht',?_⟩
  have hqmul : 4 ≤ (q:ℝ)*b := (div_le_iff₀ hb).mp hqlo
  have hinv : 1/(q:ℝ) ≤ b/4 := by
    apply (div_le_iff₀ hqr).mpr
    nlinarith [hqmul]
  intro i
  calc
    _ ≤ (P:ℝ)/(q:ℝ) := hn i
    _ = (P:ℝ)*(1/(q:ℝ)) := by ring
    _ ≤ (P:ℝ)*(b/4) := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg P)
    _ = _ := by ring

/-- The lattice point belongs to the scaled Minkowski body used in
Lemma 4.3: n=P⁻¹ Vh+w with |h|∞≤b, |w|∞≤b/4. This is expressed
in coordinates, before invoking successive minima or polar transference. -/
theorem v213_minkowski_coordinate_return {d : ℕ} (v : Fin d → ℝ) (P : ℕ)
    (hP : 0 < P) (b : ℝ) (hb : 0 < b) :
    ∃ q M : ℕ, M = q^d ∧ 0 < q ∧ (q:ℝ) ≤ 4/b+2 ∧
      ∃ t : ℝ, ∃ n : Fin d → ℤ, ∃ w : Fin d → ℝ,
        b/(M:ℝ) ≤ t ∧ t ≤ b ∧
        (∀ i, (n i:ℝ) = t*v i/(P:ℝ)+w i) ∧
        (∀ i, |w i| ≤ b/4) := by
  obtain ⟨q,M,hM,hq,hqhi,t,n,ht,ht',hn⟩ := v213_small_coordinate_return v P hP b hb
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  let w : Fin d → ℝ := fun i => (n i:ℝ)-t*v i/(P:ℝ)
  refine ⟨q,M,hM,hq,hqhi,t,n,w,ht,ht',?_,?_⟩
  · intro i
    dsimp [w]
    ring
  · intro i
    have he : (P:ℝ)*w i = -(t*v i-(P:ℝ)*(n i:ℝ)) := by
      dsimp [w]
      field_simp [hPr.ne'] <;> ring
    have h := hn i
    have hh : |(P:ℝ)*w i| ≤ (P:ℝ)*b/4 := by
      rw [he,abs_neg]
      exact h
    rw [abs_mul,abs_of_pos hPr] at hh
    apply (mul_le_mul_iff_right₀ hPr).mp
    calc
      (P:ℝ)*|w i| ≤ (P:ℝ)*b/4 := hh
      _ = (P:ℝ)*(b/4) := by ring

/-- Both lattice vectors have their denominator-clearing factor P.
The resulting skew pairing is integral, not an additional hypothesis. -/
theorem v213_lattice_skew_integral {d : ℕ} (P : ℕ)
    (C : Fin d → Fin d → ℝ) (K : Fin d → Fin d → ℤ)
    (n m : Fin d → ℤ) (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*C i j) :
    ∃ z : ℤ,
      (∑ i, ∑ j, ((P:ℝ)*(n i:ℝ))*C i j*((P:ℝ)*(m j:ℝ))) -
      (∑ i, ∑ j, ((P:ℝ)*(m i:ℝ))*C i j*((P:ℝ)*(n j:ℝ))) = (z:ℝ) := by
  refine ⟨(P:ℤ)*((∑ i, ∑ j, n i*K i j*m j)-(∑ i, ∑ j, m i*K i j*n j)),?_⟩
  have hfactor (a b : Fin d → ℤ) :
      (∑ i, ∑ j, ((P:ℝ)*(a i:ℝ))*C i j*((P:ℝ)*(b j:ℝ))) =
      (P:ℝ)*(∑ i, ∑ j, ((P:ℝ)*(a i:ℝ))*C i j*(b j:ℝ)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfactor n m,hfactor m n,v115_lattice_pair_integral P C K n m hK,
    v115_lattice_pair_integral P C K m n hK]
  push_cast
  ring

/-- Uniform threshold for the skew obstruction. The return functional
is bounded in operator norm by the Fourier packing argument. Here we
construct the threshold and discharge all three small-pair inequalities
used in the isotropic-span theorem. -/
theorem v213_uniform_isotropic_span {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (K a₀ : ℝ) (hK : 0 ≤ K) (ha₀ : 0 < a₀)
    (hB : ∀ x y, B x y = B y x)
    (hskew : ∀ x y, |C x y-C y x| ≤ K*‖x‖*‖y‖) :
    ∃ a : ℝ, 0 < a ∧ a ≤ a₀ ∧
      ∀ (S : Set E) (h : E → X) (err : E → E),
        (∀ m ∈ S, V (h m) = m+err m) →
        (∀ m ∈ S, ‖h m‖+‖err m‖ ≤ a) →
        (∀ m ∈ S, ∀ n ∈ S, ∃ z : ℤ, C n m-C m n = (z:ℝ)) →
        (∀ m ∈ S, ∀ z : X, |v112ReturnPair C B V z (h m) m| ≤ ‖z‖) →
        ∀ x ∈ Submodule.span ℝ S, ∀ y ∈ Submodule.span ℝ S, C x y = C y x := by
  let a := min a₀ (1/(4*(K+1)))
  have hden : 0 < 4*(K+1) := by linarith
  have ha : 0 < a := lt_min ha₀ (div_pos (by norm_num) hden)
  have haK : a ≤ 1/(4*(K+1)) := min_le_right _ _
  have hka : 4*(K+1)*a ≤ 1 := by
    have h := (le_div_iff₀ hden).mp haK
    nlinarith
  have haquarter : a ≤ 1/4 := by nlinarith [mul_nonneg hK ha.le]
  refine ⟨a,ha,min_le_left _ _,?_⟩
  intro S h err hv hsmall hint hpair
  apply v112_actual_return_span C B V S h err hv hB hint
  · intro m hm n hn
    exact (hpair m hm (h n)).trans (by
      have hh := hsmall n hn
      linarith [norm_nonneg (err n)])
  · intro m hm n hn
    have hm' : ‖err m‖ ≤ a := by linarith [hsmall m hm,norm_nonneg (h m)]
    have hn' : ‖err n‖ ≤ a := by linarith [hsmall n hn,norm_nonneg (h n)]
    have hk' : K*a ≤ 1/4 := by nlinarith
    calc
      _ ≤ K*‖err n‖*‖err m‖ := hskew _ _
      _ ≤ K*a*a := mul_le_mul (mul_le_mul_of_nonneg_left hn' hK) hm'
        (norm_nonneg _) (mul_nonneg hK ha.le)
      _ ≤ (1/4:ℝ)*1 := mul_le_mul hk' (by linarith) ha.le (by norm_num)
      _ = _ := by ring

/-- Transfer a bound on the effective quadratic form at a sampled
coordinate return back to the unscaled coordinate, preserving the
explicit cost M/b. The return pair identity is the paper's exact one. -/
theorem v213_effective_sample_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : ℝ) (fz sz fh sh m : E)
    (t b : ℝ) (M : ℕ) (hb : 0 < b) (hM : 0 < M) (ht : b/(M:ℝ) ≤ t)
    (hff : C fz fh = C fh fz) (hm : C fz (m-fh) = C (m-fh) fz)
    (R S U Q : ℝ) (hQ : v112EffectivePair C q fz sz fh sh = t*Q)
    (hR : |2*q+C (fz+sz) (fh+sh)-(C (fz+sz) m-C m (fz+sz))| ≤ R)
    (hS : |(C sz sh-C sh sz)/2| ≤ S)
    (hU : |C sz (m-fh)-C (m-fh) sz| ≤ U) :
    |Q| ≤ (R+S+U)*(M:ℝ)/b := by
  have h := v112_effective_return_bound C q fz sz fh sh m hff hm R S U hR hS hU
  rw [hQ] at h
  exact v112_sample_column_bound t b (M:ℝ) Q (R+S+U) hb
    (by exact_mod_cast hM) ((abs_nonneg _).trans h) ht h

end OpenAI086

namespace OpenAI086

/-- Derive both slow terms of the effective quadratic identity from a
single skew norm bound, using the actual fast/slow splitting. The fast
coordinates need not be bounded. -/
theorem v235_effective_slow_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : ℝ) (fz sz fh sh m : E)
    (K R : ℝ) (hK : 0 ≤ K)
    (hff : C fz fh = C fh fz) (hm : C fz (m-fh) = C (m-fh) fz)
    (hskew : ∀ x y, |C x y-C y x| ≤ K*‖x‖*‖y‖)
    (hR : |2*q+C (fz+sz) (fh+sh)-(C (fz+sz) m-C m (fz+sz))| ≤ R) :
    |v112EffectivePair C q fz sz fh sh| ≤
      R+K*‖sz‖*(‖sh‖/2+‖m-fh‖) := by
  have hS : |(C sz sh-C sh sz)/2| ≤ K*‖sz‖*‖sh‖/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hskew sz sh) (by norm_num)
  have h := v112_effective_return_bound C q fz sz fh sh m hff hm R
    (K*‖sz‖*‖sh‖/2) (K*‖sz‖*‖m-fh‖) hR hS (hskew sz (m-fh))
  calc
    _ ≤ R+K*‖sz‖*‖sh‖/2+K*‖sz‖*‖m-fh‖ := h
    _ = _ := by ring

/-- A sampled coordinate estimate in the actual bilinear convention.
Isotropy on the fast subspace supplies both vanishing skew pairings.
The residual and slow horizontal norms enter, not the fast norms. -/
theorem v235_effective_coordinate {X E : Type*}
    [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V Vf Vs : X →ₗ[ℝ] E) (U : Submodule ℝ E)
    (hsplit : ∀ x, V x = Vf x+Vs x)
    (hfast : ∀ x, Vf x ∈ U)
    (hiso : ∀ x ∈ U, ∀ y ∈ U, C x y = C y x)
    (z e : X) (m : E) (hm : m ∈ U)
    (t b M K R : ℝ) (hb : 0 < b) (hM : 0 < M) (ht : b/M ≤ t)
    (hK : 0 ≤ K) (hskew : ∀ x y, |C x y-C y x| ≤ K*‖x‖*‖y‖)
    (hR : |v112ReturnPair C B V z (t • e) m| ≤ R) :
    |v112EffectivePair C (B z e) (Vf z) (Vs z) (Vf e) (Vs e)| ≤
      (R+K*‖Vs z‖*(‖Vs (t • e)‖/2+‖m-Vf (t • e)‖))*M/b := by
  have hp : |2*B z (t • e)+C (Vf z+Vs z) (Vf (t • e)+Vs (t • e))-
      (C (Vf z+Vs z) m-C m (Vf z+Vs z))| ≤ R := by
    simpa only [v112ReturnPair, hsplit] using hR
  have h := v235_effective_slow_bound C (B z (t • e)) (Vf z) (Vs z)
    (Vf (t • e)) (Vs (t • e)) m K R hK
    (hiso _ (hfast z) _ (hfast _))
    (hiso _ (hfast z) _ (U.sub_mem hm (hfast _))) hskew hp
  have he : v112EffectivePair C (B z (t • e)) (Vf z) (Vs z)
      (Vf (t • e)) (Vs (t • e)) =
      t*v112EffectivePair C (B z e) (Vf z) (Vs z) (Vf e) (Vs e) := by
    unfold v112EffectivePair
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply]
    ring
  rw [he] at h
  exact v112_sample_column_bound t b M _ _ hb hM ((abs_nonneg _).trans h) ht h

/-- The zero-horizontal-dimension case of the final Weyl step. A short
return bound on 2B controls the full ordinary quadratic pairing. -/
theorem v235_zero_horizontal {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (a : ℝ) (ha : 0 < a)
    (hreturn : ∀ h, ‖h‖ ≤ a → ∀ z, |2*B z h| ≤ ‖z‖)
    (z e : X) (he : ‖e‖ ≤ 1) : |B z e| ≤ ‖z‖/a := by
  have ht : ‖(a/2) • e‖ ≤ a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < a/2)]
    calc
      _ ≤ (a/2)*1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ a := by linarith
  have h := hreturn ((a/2) • e) ht z
  have hid : 2*B z ((a/2) • e) = a*B z e := by
    simp only [map_smul, smul_eq_mul]
    ring
  rw [hid, abs_mul, abs_of_pos ha] at h
  apply (le_div_iff₀ ha).mpr
  simpa [mul_comm] using h

/-- At an actual return, the fast residual is the negative fast
projection of the return error. The bound uses only contractivity of
the fast projection, never the size of the original horizontal map. -/
theorem v235_fast_residual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →ₗ[ℝ] E) (u m err : E) (hu : u = m+err)
    (hm : P m = m) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) :
    m-P u = -P err ∧ ‖m-P u‖ ≤ ‖err‖ := by
  have he : m-P u = -P err := by
    rw [hu, map_add, hm]
    abel
  exact ⟨he, by rw [he, norm_neg]; exact hP err⟩

end OpenAI086
