import Mathlib

/-! Lemma 4.3, p.17: exact antisymmetrization and the integer obstruction.
The bounds on actual Fourier returns and geometry of numbers remain inputs. -/
namespace OpenAI086

theorem v27_return_antisymmetry {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (m m' d d' : E) (q : ℝ) :
    let A := fun u v => C u v - C v u
    (q + C (m'+d') (m+d) - A (m'+d') m) -
      (q + C (m+d) (m'+d') - A (m+d) m') = A d' d - A m' m := by
  dsimp
  simp only [map_add, LinearMap.add_apply]
  ring

/-- Once the two return pairings and the small-return skew pairing are
small enough, the integral lattice skew pairing vanishes exactly. -/
theorem v27_integral_skew_zero (p q e : ℝ) (z : ℤ)
    (hid : p-q = e-(z : ℝ))
    (hp : |p| ≤ 1/4) (hq : |q| ≤ 1/4) (he : |e| ≤ 1/4) : z = 0 := by
  have hz : |(z : ℝ)| ≤ 3/4 := by
    rw [abs_le] at hp hq he ⊢
    constructor <;> linarith
  by_contra hn
  have h1 : (1 : ℤ) ≤ |z| := by
    have hpos : 0 < |z| := abs_pos.mpr hn
    omega
  have h2 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast h1
  linarith

/-- Finite Plancherel packing obstruction. The analytic construction of
actual disjoint Fourier balls is separate from this summation step. -/
theorem v27_return_energy_obstruction (n : ℕ) (E c : ℝ)
    (energy : ℕ → ℝ) (hlower : ∀ j < n, c ≤ energy j)
    (hupper : (∑ j ∈ Finset.range n, energy j) ≤ E) : (n : ℝ)*c ≤ E := by
  calc
    (n : ℝ)*c = ∑ j ∈ Finset.range n, c := by simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range n, energy j := Finset.sum_le_sum
      (fun j hj => hlower j (Finset.mem_range.mp hj))
    _ ≤ E := hupper

end OpenAI086

namespace OpenAI086

/-! V112: connect the actual short-return pairing to isotropy. The
quantitative Fourier return norm and lattice integrality remain visible. -/

/-- Evaluation of the frequency increment Ω(h,m) at z, in the exact
bilinear convention of Lemma 4.3. -/
def v112ReturnPair {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (z h : X) (m : E) : ℝ :=
  2*B z h + C (V z) (V h) - (C (V z) m - C m (V z))

/-- Antisymmetrization with actual horizontal returns Vh=m+d. -/
theorem v112_return_pair_skew {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (h h' : X) (m m' d d' : E)
    (hv : V h = m+d) (hv' : V h' = m'+d') (hs : B h' h = B h h') :
    v112ReturnPair C B V h' h m - v112ReturnPair C B V h h' m' =
      (C d' d - C d d') - (C m' m - C m m') := by
  unfold v112ReturnPair
  rw [hv,hv',hs]
  simp only [map_add, LinearMap.add_apply]
  ring

/-- The integral skew pairing of two genuine short returns is zero.
The three 1/4 estimates follow in the paper from the short-return
threshold, the Fourier bound and the norm of the skew form. -/
theorem v112_short_return_skew_zero {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (h h' : X) (m m' d d' : E)
    (hv : V h = m+d) (hv' : V h' = m'+d') (hs : B h' h = B h h')
    (z : ℤ) (hz : C m' m - C m m' = (z:ℝ))
    (hp : |v112ReturnPair C B V h' h m| ≤ 1/4)
    (hq : |v112ReturnPair C B V h h' m'| ≤ 1/4)
    (he : |C d' d - C d d'| ≤ 1/4) : C m' m - C m m' = 0 := by
  have hid := v112_return_pair_skew C B V h h' m m' d d' hv hv' hs
  rw [hz] at hid
  have hz0 := v27_integral_skew_zero _ _ _ z hid hp hq he
  simp [hz,hz0]

/-- A norm bound on a return functional gives the two short-return
pairing estimates directly, with no bound on V. -/
theorem v112_small_pair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] ℝ) (x : X) (hL : ‖L‖ ≤ 1) (hx : ‖x‖ ≤ 1/4) :
    |L x| ≤ 1/4 := by
  calc
    |L x| = ‖L x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg x)
    _ ≤ 1/4 := by simpa using hx

end OpenAI086
