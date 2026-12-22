import Mathlib
import OpenAI086.PaperProofs.PaperWeylReturns

/-! Algebraic and subspace steps of the actual Weyl alternative. The
finite short-return directions generate a real isotropic subspace.
Rational height and the lattice-minima/transference estimates remain
separate obligations. -/
namespace OpenAI086
section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exact chart translation identity, before reducing the integral
lattice term modulo one. No bound on the horizontal oscillation u is
needed for the error term B d (u-n). -/
theorem v39_chart_return_phase (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (u n m d : E) :
    B (u+m+d) ((u+m+d)-(n+m))-B u (u-n) =
      B u d+B m u+B d (u-n)-B m n+B m d+B d d := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

/-- Vanishing of a bilinear form on all generating pairs implies
vanishing on the entire span, including a span of unbounded cardinality. -/
theorem v39_isotropic_span (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (S : Set E)
    (h : ∀ x ∈ S, ∀ y ∈ S, B x y = 0) :
    ∀ x ∈ Submodule.span ℝ S, ∀ y ∈ Submodule.span ℝ S, B x y = 0 := by
  intro x hx y hy
  have hygen : ∀ z ∈ S, B z y = 0 := by
    intro z hz
    have hsub : Submodule.span ℝ S ≤ LinearMap.ker (B z) :=
      Submodule.span_le.mpr (fun w hw => LinearMap.mem_ker.mpr (h z hz w hw))
    exact LinearMap.mem_ker.mp (hsub hy)
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun z => B z y
      map_add' := by intro a b; simp [map_add, LinearMap.add_apply]
      map_smul' := by intro c a; simp [map_smul, LinearMap.smul_apply] }
  have hsub : Submodule.span ℝ S ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (fun z hz => LinearMap.mem_ker.mpr (hygen z hz))
  exact LinearMap.mem_ker.mp (hsub hx)

/-- The effective quadratic identity (page 18) evaluated on two
arbitrary vectors. C is the full chart bilinear form. The fast-fast
symmetry hypothesis is exactly isotropy for C-C^T, not C=0 on U. -/
theorem v39_effective_quadratic (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (fu su fv sv : E) (hff : C fu fv = C fv fu) :
    C (fu+su) (fv+sv) - (C (fu+su) fv - C fv (fu+su)) =
      (C (fu+su) (fv+sv)+C (fv+sv) (fu+su))/2 +
      (C fu sv-C sv fu)/2 + (C fv su-C su fv)/2 +
      (C su sv-C sv su)/2 := by
  simp only [map_add, LinearMap.add_apply]
  rw [hff]
  ring

end
end OpenAI086

namespace OpenAI086

/-! V112: short-return span and the final effective quadratic step. -/

/-- The skew bilinear form C-Cᵀ. -/
def v112Skew {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  C - { toFun := fun x =>
          { toFun := fun y => C y x
            map_add' := by intro a b; simp [map_add, LinearMap.add_apply]
            map_smul' := by intro r a; simp [map_smul, LinearMap.smul_apply] }
        map_add' := by intro a b; ext y; simp [map_add, LinearMap.add_apply]
        map_smul' := by intro r a; ext y; simp [map_smul, LinearMap.smul_apply] }

/-- Isotropy of the span of actual return lattice vectors, not just a
finite proxy. The representation and quantitative smallness of each
return remain explicit geometric and analytic premises. -/
theorem v112_actual_return_span {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (S : Set E) (h : E → X) (err : E → E)
    (hV : ∀ m ∈ S, V (h m) = m+err m)
    (hB : ∀ x y, B x y = B y x)
    (hint : ∀ m ∈ S, ∀ n ∈ S, ∃ z : ℤ, C n m - C m n = (z:ℝ))
    (hp : ∀ m ∈ S, ∀ n ∈ S, |v112ReturnPair C B V (h n) (h m) m| ≤ 1/4)
    (he : ∀ m ∈ S, ∀ n ∈ S, |C (err n) (err m)-C (err m) (err n)| ≤ 1/4) :
    ∀ x ∈ Submodule.span ℝ S, ∀ y ∈ Submodule.span ℝ S, C x y = C y x := by
  have hgen : ∀ x ∈ S, ∀ y ∈ S, v112Skew C x y = 0 := by
    intro x hx y hy
    obtain ⟨z,hz⟩ := hint y hy x hx
    have hz0 := v112_short_return_skew_zero C B V (h y) (h x) y x (err y) (err x)
      (hV y hy) (hV x hx) (hB _ _) z hz (hp y hy x hx) (hp x hx y hy) (he y hy x hx)
    simpa [v112Skew, LinearMap.sub_apply] using hz0
  intro x hx y hy
  have hzero := v39_isotropic_span (v112Skew C) S hgen x hx y hy
  exact sub_eq_zero.mp (by simpa [v112Skew, LinearMap.sub_apply] using hzero)

/-- Twice the effective ordinary quadratic form in the paper's fast/slow
splitting, evaluated on two vectors. -/
def v112EffectivePair {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : ℝ) (fz sz fh sh : E) : ℝ :=
  2*q + (C (fz+sz) (fh+sh)+C (fh+sh) (fz+sz))/2 +
    (C fz sh-C sh fz)/2 + (C fh sz-C sz fh)/2

/-- Exact final identity for the return pairing. The unbounded fast-fast
contribution cancels by isotropy, as does the fast pairing with m-fh. -/
theorem v112_effective_return_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : ℝ) (fz sz fh sh m : E)
    (hff : C fz fh = C fh fz) (hm : C fz (m-fh) = C (m-fh) fz) :
    2*q+C (fz+sz) (fh+sh)-(C (fz+sz) m-C m (fz+sz)) =
      v112EffectivePair C q fz sz fh sh + (C sz sh-C sh sz)/2 -
        (C sz (m-fh)-C (m-fh) sz) := by
  unfold v112EffectivePair
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hm ⊢
  linarith

/-- The remaining quadratic pairing is controlled by the return bound
and two slow terms; no estimate of the fast horizontal matrix is used. -/
theorem v112_effective_return_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : ℝ) (fz sz fh sh m : E)
    (hff : C fz fh = C fh fz) (hm : C fz (m-fh) = C (m-fh) fz)
    (R S U : ℝ)
    (hR : |2*q+C (fz+sz) (fh+sh)-(C (fz+sz) m-C m (fz+sz))| ≤ R)
    (hS : |(C sz sh-C sh sz)/2| ≤ S)
    (hU : |C sz (m-fh)-C (m-fh) sz| ≤ U) :
    |v112EffectivePair C q fz sz fh sh| ≤ R+S+U := by
  have hid := v112_effective_return_identity C q fz sz fh sh m hff hm
  rw [abs_le] at hR hS hU ⊢
  constructor <;> linarith [hR.1,hR.2,hS.1,hS.2,hU.1,hU.2]

/-- Passing from a sampled coordinate return t e_j to e_j costs at most
M/b when the spacing t≥b/M is available. -/
theorem v112_sample_column_bound (t b M x K : ℝ) (hb : 0 < b) (hM : 0 < M)
    (hK : 0 ≤ K) (ht : b/M ≤ t) (hx : |t*x| ≤ K) : |x| ≤ K*M/b := by
  have ht0 : 0 < t := (div_pos hb hM).trans_le ht
  rw [abs_mul,abs_of_pos ht0] at hx
  have h := (mul_le_mul_of_nonneg_right ht (abs_nonneg x)).trans hx
  have h' : b*|x| ≤ K*M := by
    have he : b/M*|x| = (b*|x|)/M := by ring
    rw [he] at h
    exact (div_le_iff₀ hM).mp h
  apply (le_div_iff₀ hb).mpr
  simpa [mul_comm] using h'

end OpenAI086

namespace OpenAI086
open scoped BigOperators

/-- The elementary pigeonhole step for the d+1 successive-minimum gaps.
The intervals need only be disjoint; no assumption of distinct minima. -/
theorem v112_empty_minimum_gap (d : ℕ) (lam : Fin d → ℝ)
    (J : Fin (d+1) → Set ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j)) :
    ∃ i, ∀ j, lam j ∉ J i := by
  classical
  by_contra h
  push_neg at h
  let f : Fin (d+1) → Fin d := fun i => Classical.choose (h i)
  have hf : ∀ i, lam (f i) ∈ J i := fun i => Classical.choose_spec (h i)
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    have hi := hf i
    have hj := hf j
    rw [he] at hi
    exact (Set.disjoint_left.mp (hd i j hn)) hi hj
  have hc := Fintype.card_le_of_injective f hinj
  simp at hc

/-- An explicit empty geometric gap as in the proof: adjacent half-open
intervals (b/L^(i+1), b/L^i] are disjoint. -/
theorem v112_geometric_minimum_gap (d : ℕ) (lam : Fin d → ℝ) (b L : ℝ)
    (hb : 0 < b) (hL : 1 < L) :
    ∃ i : Fin (d+1), ∀ j, lam j ∉ Set.Ioc (b/L^(i.val+1)) (b/L^i.val) := by
  apply v112_empty_minimum_gap d lam
  intro i j hij
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply Set.disjoint_left.mpr
    intro x hi hj
    have hp : L^(i.val+1) ≤ L^j.val := pow_le_pow_right₀ hL.le hlt
    have hdiv : b/L^j.val ≤ b/L^(i.val+1) :=
      div_le_div_of_nonneg_left hb.le (pow_pos (by linarith : 0 < L) _) hp
    exact (not_lt_of_ge (hj.2.trans hdiv)) hi.1
  · apply Set.disjoint_left.mpr
    intro x hi hj
    have hp : L^(j.val+1) ≤ L^i.val := pow_le_pow_right₀ hL.le hgt
    have hdiv : b/L^i.val ≤ b/L^(j.val+1) :=
      div_le_div_of_nonneg_left hb.le (pow_pos (by linarith : 0 < L) _) hp
    exact (not_lt_of_ge (hi.2.trans hdiv)) hj.1

/-- From the product bound and the lower bound on every opposite
minimum product, extract the same upper bound on each individual term.
This is the scalar step after Minkowski's second theorem. -/
theorem v112_product_to_individual {I : Type*} [Fintype I] (f : I → ℝ)
    (K : ℝ) (hlo : ∀ i, 1 ≤ f i) (hprod : (∏ i, f i) ≤ K) (i : I) : f i ≤ K := by
  classical
  have hp : (1:ℝ) ≤ ∏ j ∈ Finset.univ.erase i, f j := by
    calc
      (1:ℝ) = ∏ _j ∈ Finset.univ.erase i, (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => hlo j)
  have he := Finset.prod_erase_mul (Finset.univ : Finset I) f (Finset.mem_univ i)
  have hi : 0 ≤ f i := (zero_le_one.trans (hlo i))
  calc
    f i = 1*f i := by ring
    _ ≤ (∏ j ∈ Finset.univ.erase i, f j)*f i := mul_le_mul_of_nonneg_right hp hi
    _ = ∏ j, f j := he
    _ ≤ K := hprod

/-- Pigeonhole principle for equally spaced samples on a partitioned
horizontal torus. The bin assignment can be the coordinatewise floor;
its geometric residual estimate is proved separately below. -/
theorem v112_torus_collision (N q d : ℕ) (hN : q^d < N)
    (bin : Fin N → (Fin d → Fin q)) :
    ∃ i j : Fin N, i.val < j.val ∧ bin i = bin j := by
  classical
  by_contra h
  push_neg at h
  have hinj : Function.Injective bin := by
    intro i j he
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · exact h i j hh he
    · exact h j i hh he.symm
  have hc := Fintype.card_le_of_injective bin hinj
  simp [Fintype.card_fun] at hc
  omega

/-- Samples in one coordinate bin differ by at most its width, after
subtracting their integer lattice components. -/
theorem v112_torus_bin_residual {d : ℕ} (u v : Fin d → ℝ)
    (m n : Fin d → ℤ) (low : Fin d → ℝ) (w : ℝ)
    (hu : ∀ i, low i ≤ u i-(m i:ℝ) ∧ u i-(m i:ℝ) ≤ low i+w)
    (hv : ∀ i, low i ≤ v i-(n i:ℝ) ∧ v i-(n i:ℝ) ≤ low i+w) :
    ∀ i, |(v i-u i)-((n i-m i:ℤ):ℝ)| ≤ w := by
  intro i
  rw [abs_le, Int.cast_sub]
  constructor <;> linarith [(hu i).1,(hu i).2,(hv i).1,(hv i).2]

/-- If the samples use t_i=b*i/M, a collision has the spacing needed in
Lemma 4.3. -/
theorem v112_sample_spacing (i j M : ℕ) (hij : i < j) (hj : j ≤ M)
    (b : ℝ) (hb : 0 < b) :
    b/(M:ℝ) ≤ b*((j:ℝ)-(i:ℝ))/(M:ℝ) ∧
      b*((j:ℝ)-(i:ℝ))/(M:ℝ) ≤ b := by
  have hM : (0:ℝ) < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hd : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
  have hJ : (j:ℝ) ≤ (M:ℝ) := by exact_mod_cast hj
  have hI : (0:ℝ) ≤ (i:ℝ) := by positivity
  constructor
  · apply (div_le_div_iff_of_pos_right hM).mpr
    nlinarith [mul_nonneg hb.le (show 0 ≤ (j:ℝ)-(i:ℝ)-1 by linarith)]
  · apply (div_le_iff₀ hM).mpr
    nlinarith [mul_nonneg hb.le (show 0 ≤ (M:ℝ)-((j:ℝ)-(i:ℝ)) by linarith)]

end OpenAI086

namespace OpenAI086

/-- Construct the coordinate bins using the fractional part, not an
abstract bin assignment. -/
theorem v112_floor_bin (q : ℕ) (hq : 0 < q) (x : ℝ) :
    ∃ a : Fin q, (a.val:ℝ)/q ≤ x-(Int.floor x:ℝ) ∧
      x-(Int.floor x:ℝ) < ((a.val:ℝ)+1)/q := by
  let f := x-(Int.floor x:ℝ)
  let k := Int.floor (f*(q:ℝ))
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le x)
  have hf1 : f < 1 := by dsimp [f]; linarith [Int.lt_floor_add_one x]
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hk0 : 0 ≤ k := by
    apply Int.le_floor.mpr
    simpa using mul_nonneg hf0 hqr.le
  have hkq : k < (q:ℤ) := by
    have h := Int.floor_le (f*(q:ℝ))
    have hh : f*(q:ℝ) < q := by nlinarith
    have hr : (k:ℝ) < (q:ℝ) := h.trans_lt hh
    exact_mod_cast hr
  have hcast : (k.toNat:ℤ) = k := Int.toNat_of_nonneg hk0
  have hnat : k.toNat < q := by omega
  have hreal : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast hcast
  refine ⟨⟨k.toNat,hnat⟩,?_,?_⟩
  · apply (div_le_iff₀ hqr).mpr
    change (k.toNat:ℝ) ≤ f*(q:ℝ)
    rw [hreal]
    exact Int.floor_le _
  · apply (lt_div_iff₀ hqr).mpr
    change f*(q:ℝ) < (k.toNat:ℝ)+1
    rw [hreal]
    exact Int.lt_floor_add_one _

/-- Actual coordinate return from samples of a horizontal line, modulo
Z^d. M+1 samples suffice when M≥q^d. No bound on the real horizontal
frequencies is required. -/
theorem v112_sampled_torus_return {d : ℕ} (v : Fin d → ℝ)
    (q M : ℕ) (hq : 0 < q) (hM : q^d ≤ M) (b : ℝ) (hb : 0 < b) :
    ∃ t : ℝ, ∃ m : Fin d → ℤ, b/(M:ℝ) ≤ t ∧ t ≤ b ∧
      ∀ i, |t*v i-(m i:ℝ)| ≤ 1/(q:ℝ) := by
  classical
  have hM0 : 0 < M := (pow_pos hq d).trans_le hM
  have hMr : (0:ℝ) < M := by exact_mod_cast hM0
  let u : Fin (M+1) → Fin d → ℝ := fun j i => b*(j.val:ℝ)/(M:ℝ)*v i
  let bin : Fin (M+1) → Fin d → Fin q := fun j i =>
    Classical.choose (v112_floor_bin q hq (u j i))
  have hbin (j : Fin (M+1)) (i : Fin d) :
      ((bin j i).val:ℝ)/q ≤ u j i-(Int.floor (u j i):ℝ) ∧
      u j i-(Int.floor (u j i):ℝ) < (((bin j i).val:ℝ)+1)/q :=
    Classical.choose_spec (v112_floor_bin q hq (u j i))
  obtain ⟨j,k,hjk,heq⟩ := v112_torus_collision (M+1) q d (by omega) bin
  let t := b*((k.val:ℝ)-(j.val:ℝ))/(M:ℝ)
  let m : Fin d → ℤ := fun i => Int.floor (u k i)-Int.floor (u j i)
  have ht := v112_sample_spacing j.val k.val M hjk (by have := k.isLt; omega) b hb
  refine ⟨t,m,ht.1,ht.2,?_⟩
  intro i
  have hh : bin j i = bin k i := congrFun heq i
  have hj := hbin j i
  have hk := hbin k i
  change ((bin j i).val:ℝ)/q ≤ u j i-(Int.floor (u j i):ℝ) ∧
    u j i-(Int.floor (u j i):ℝ) < (((bin j i).val:ℝ)+1)/q at hj
  change ((bin k i).val:ℝ)/q ≤ u k i-(Int.floor (u k i):ℝ) ∧
    u k i-(Int.floor (u k i):ℝ) < (((bin k i).val:ℝ)+1)/q at hk
  rw [hh] at hj
  have hlow : |(u k i-u j i)-(m i:ℝ)| ≤ 1/(q:ℝ) := by
    dsimp [m]
    rw [abs_le, Int.cast_sub]
    have he : (((bin k i).val:ℝ)+1)/q = ((bin k i).val:ℝ)/q+1/q := by ring
    rw [he] at hj hk
    constructor <;> linarith [hj.1,hj.2,hk.1,hk.2]
  have he : u k i-u j i = t*v i := by dsimp [u,t]; ring
  rwa [he] at hlow

end OpenAI086
