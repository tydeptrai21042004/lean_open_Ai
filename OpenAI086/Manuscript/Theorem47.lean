import Mathlib

/-!
# Theorem 4.7 (Leng-Sah-Sawhney), the one external hypothesis

The manuscript quotes the quantitative inverse theorem for the `U³[L]` norm
(Leng, Sah and Sawhney, the case `s = 2` of their Theorem 1.2).  Here it is a
*proposition* `LengSahSawhney`; it is not an axiom and nothing is claimed to prove it.
A result that uses it must take `(h : LengSahSawhney)` as a visible hypothesis.

The statement uses the coordinates in which the manuscript applies the theorem
(proof of Lemma 4.9, p. 24).  In second-kind Malcev coordinates adapted to the
central subgroup `G₂`, a degree-two filtered nilmanifold is
`G = ℝ^p × ℝ^r`, `(z,s)(z',s') = (z+z', s+s'+B(z,z'))`, with `Γ = ℤ^p × ℤ^r`.  As
`Γ` is a subgroup, the structure constants of `B` are integers.  An adapted
polynomial sequence has affine `z(n)` and quadratic `s(n)`, with unrestricted real
coefficients.  The Lipschitz bound is recorded in coordinates over the box
`|z|_∞ ≤ 2`; p. 24 explains why this follows from the Malcev metric with a
quasipolynomial loss, which the constant `C` absorbs.

In contrast to the older `V51LSSExternalInput`, the group, the orbit and the
invariance are explicit and `C` is uniform in `L`, `f`, `δ`.  (In the older version
"is a nilmanifold" was an arbitrary proposition supplied by the witness, so that
hypothesis carried no information.)
-/

namespace OpenAI086.Manuscript

open Finset

noncomputable section

/-! ### The discrete `U³[L]` norm -/

/-- Extension by zero from `{1, ..., L}`. -/
def cutoffL (L : ℕ) (f : ℤ → ℂ) (x : ℤ) : ℂ := if 1 ≤ x ∧ x ≤ L then f x else 0

/-- The sum of the eight-fold product over all three-dimensional cubes. -/
def cubeSum (L : ℕ) (f : ℤ → ℂ) : ℂ :=
  let g := cutoffL L f
  let c : ℂ → ℂ := starRingEnd ℂ
  ∑ x ∈ Icc (1 : ℤ) L, ∑ a ∈ Icc (-(L : ℤ)) L, ∑ b ∈ Icc (-(L : ℤ)) L,
    ∑ e ∈ Icc (-(L : ℤ)) L,
      g x * c (g (x + a)) * c (g (x + b)) * c (g (x + e)) * g (x + a + b) *
        g (x + a + e) * g (x + b + e) * c (g (x + a + b + e))

/-- `‖f‖_{U³[L]}`, normalized by the indicator of the interval. -/
def gowersU3 (L : ℕ) (f : ℤ → ℂ) : ℝ :=
  (‖cubeSum L f‖ / ‖cubeSum L fun _ => 1‖) ^ (1 / 8 : ℝ)

/-! ### Two-step nilmanifolds in Malcev coordinates -/

/-- Integer structure constants of a two-step group with horizontal dimension `p`
and central dimension `r`. -/
structure TwoStep (p r : ℕ) where
  coeff : Fin r → Fin p → Fin p → ℤ

namespace TwoStep

variable {p r : ℕ} (G : TwoStep p r)

/-- The bilinear map `B`. -/
def B (z z' : Fin p → ℝ) : Fin r → ℝ :=
  fun k => ∑ i, ∑ j, (G.coeff k i j : ℝ) * z i * z' j

/-- The group law. -/
def mul (a b : (Fin p → ℝ) × (Fin r → ℝ)) : (Fin p → ℝ) × (Fin r → ℝ) :=
  (a.1 + b.1, a.2 + b.2 + G.B a.1 b.1)

theorem B_add_left (x y z : Fin p → ℝ) : G.B (x + y) z = G.B x z + G.B y z := by
  funext k
  show ∑ i, ∑ j, (G.coeff k i j : ℝ) * (x i + y i) * z j =
    ∑ i, ∑ j, (G.coeff k i j : ℝ) * x i * z j + ∑ i, ∑ j, (G.coeff k i j : ℝ) * y i * z j
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem B_add_right (x y z : Fin p → ℝ) : G.B x (y + z) = G.B x y + G.B x z := by
  funext k
  show ∑ i, ∑ j, (G.coeff k i j : ℝ) * x i * (y j + z j) =
    ∑ i, ∑ j, (G.coeff k i j : ℝ) * x i * y j + ∑ i, ∑ j, (G.coeff k i j : ℝ) * x i * z j
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The displayed law is associative, so it is a genuine group law. -/
theorem mul_assoc' (a b c : (Fin p → ℝ) × (Fin r → ℝ)) :
    G.mul (G.mul a b) c = G.mul a (G.mul b c) := by
  refine Prod.ext ?_ ?_
  · exact add_assoc _ _ _
  · show a.2 + b.2 + G.B a.1 b.1 + c.2 + G.B (a.1 + b.1) c.1 =
      a.2 + (b.2 + c.2 + G.B b.1 c.1) + G.B a.1 (b.1 + c.1)
    rw [B_add_left, B_add_right]
    abel

/-- Integer points as real points. -/
def latticePt (m : Fin p → ℤ) (k : Fin r → ℤ) : (Fin p → ℝ) × (Fin r → ℝ) :=
  (fun i => (m i : ℝ), fun j => (k j : ℝ))

/-- `F` is a function on `G/Γ`. -/
def Invariant (F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ) : Prop :=
  ∀ a m k, F (G.mul a (latticePt m k)) = F a

/-- An invariant function is periodic in the central coordinates. -/
theorem Invariant.central {F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ} (hF : G.Invariant F)
    (z : Fin p → ℝ) (s : Fin r → ℝ) (k : Fin r → ℤ) :
    F (z, s + fun j => (k j : ℝ)) = F (z, s) := by
  have h := hF (z, s) (fun _ => 0) k
  have e : G.mul (z, s) (latticePt (fun _ => 0) k) = (z, s + fun j => (k j : ℝ)) := by
    refine Prod.ext ?_ ?_
    · funext i
      show z i + ((0 : ℤ) : ℝ) = z i
      rw [Int.cast_zero, add_zero]
    · funext j
      show s j + (k j : ℝ) + ∑ i, ∑ l, (G.coeff j i l : ℝ) * z i * ((0 : ℤ) : ℝ) =
        s j + (k j : ℝ)
      simp
  rwa [e] at h

/-- The shift used on p. 24: `F(z,s) = F(z - m, s - B(z,m))` for integral `m`. -/
theorem Invariant.horizontal {F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ} (hF : G.Invariant F)
    (z : Fin p → ℝ) (s : Fin r → ℝ) (m : Fin p → ℤ) :
    F (z - (fun i => (m i : ℝ)), s - G.B z (fun i => (m i : ℝ))) = F (z, s) := by
  have h := hF (z, s) (fun i => -m i) (fun _ => 0)
  have e : G.mul (z, s) (latticePt (fun i => -m i) (fun _ => 0)) =
      (z - (fun i => (m i : ℝ)), s - G.B z (fun i => (m i : ℝ))) := by
    refine Prod.ext ?_ ?_
    · funext i
      show z i + ((-m i : ℤ) : ℝ) = z i - (m i : ℝ)
      push_cast
      ring
    · funext k
      show s k + ((0 : ℤ) : ℝ) + ∑ i, ∑ j, (G.coeff k i j : ℝ) * z i * ((-m j : ℤ) : ℝ) =
        s k - ∑ i, ∑ j, (G.coeff k i j : ℝ) * z i * (m j : ℝ)
      have h1 : ∑ i, ∑ j, (G.coeff k i j : ℝ) * z i * ((-m j : ℤ) : ℝ) =
          -∑ i, ∑ j, (G.coeff k i j : ℝ) * z i * (m j : ℝ) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [h1, Int.cast_zero, add_zero, sub_eq_add_neg]
  rwa [e] at h

end TwoStep

/-- An adapted degree-two polynomial orbit; all coefficients are unrestricted. -/
def polyOrbit {p r : ℕ} (z0 θ : Fin p → ℝ) (s0 s1 s2 : Fin r → ℝ) (n : ℤ) :
    (Fin p → ℝ) × (Fin r → ℝ) :=
  (fun i => z0 i + n * θ i, fun k => s0 k + n * s1 k + (n : ℝ) ^ 2 * s2 k)

/-- The bound `exp(C (1 + log(1/δ))^C)`. -/
def quasiBound (C : ℕ) (δ : ℝ) : ℝ := Real.exp (C * (1 + Real.log (1 / δ)) ^ C)

/-- The conclusion of Theorem 4.7 for one function, with constant `C`. -/
def InverseWitness (C L : ℕ) (f : ℤ → ℂ) (δ : ℝ) : Prop :=
  ∃ (p r : ℕ) (G : TwoStep p r) (z0 θ : Fin p → ℝ) (s0 s1 s2 : Fin r → ℝ)
    (F : (Fin p → ℝ) × (Fin r → ℝ) → ℂ) (M ε : ℝ),
    ((p + r : ℕ) : ℝ) ≤ C * (1 + Real.log (1 / δ)) ^ C ∧
    M ≤ quasiBound C δ ∧
    (∀ k i j, |(G.coeff k i j : ℝ)| ≤ M) ∧
    G.Invariant F ∧
    (∀ a, ‖F a‖ ≤ M) ∧
    (∀ a b, (∀ i, |a.1 i| ≤ 2) → (∀ i, |b.1 i| ≤ 2) → ‖F a - F b‖ ≤ M * dist a b) ∧
    0 < ε ∧ ε⁻¹ ≤ M ∧
    ε ≤ ‖(∑ n ∈ Icc (1 : ℤ) L, f n * F (polyOrbit z0 θ s0 s1 s2 n)) / (L : ℂ)‖

/-- **Theorem 4.7 (Leng-Sah-Sawhney), as a named hypothesis.** -/
def LengSahSawhney : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (L : ℕ) (f : ℤ → ℂ) (δ : ℝ), 1 ≤ L → 0 < δ → δ ≤ 1 →
    (∀ n, ‖f n‖ ≤ 1) → δ ≤ gowersU3 L f → InverseWitness C L f δ

end

end OpenAI086.Manuscript
