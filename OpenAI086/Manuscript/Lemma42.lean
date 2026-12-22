import OpenAI086.Manuscript.Cramer

/-!
# Definition 4.1 and Lemma 4.2 of the manuscript (pp. 15-16)

A quadratic chart atom on horizontal coordinates indexed by a finite type `ι`:

  `φ(y) = c e(λy² + βy) ∑_{n ∈ ℤ^ι} χ(θy - n) e((θy)ᵀ C (θy - n))`.

The series is an infinite sum (`tsum`); for compactly supported `χ` only finitely many
terms are nonzero (`term_support`).

Lemma 4.2, exact identities:
* `eval_conj`: complex conjugation;
* `eval_scale`: rescaling of the argument;
* `eval_translate`: translation, with the decomposition `a = m₀ + a₀`, `m₀ ∈ P ℤ^ι`,
  `0 ≤ a₀ < P`, exactly as on p. 16; the new amplitude has support radius `R + P`
  and the same supremum (`translate_support`, `translate_norm`);
* `eval_mul`: the product of two atoms, by the direct sum of the horizontal coordinates
  and the block diagonal matrix;
* `exists_period`: a period `P ≤ H^(d²)` clearing the denominators of `C`.

Not done here: the Gevrey derivative bounds of the new amplitudes (product rule).
-/

namespace OpenAI086.Manuscript.Chart

open Finset Complex
open scoped Classical Real

noncomputable section

/-! ### The phase `e(t) = exp(2πit)` -/

def ep (t : ℝ) : ℂ := Complex.exp (((2 * π * t : ℝ) : ℂ) * I)

theorem ep_add (s t : ℝ) : ep (s + t) = ep s * ep t := by
  unfold ep
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ep_norm (t : ℝ) : ‖ep t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ep_int (z : ℤ) : ep (z : ℝ) = 1 := by
  unfold ep
  have h := Complex.exp_int_mul_two_pi_mul_I z
  rw [← h]
  congr 1
  push_cast
  ring

theorem ep_zero : ep 0 = 1 := by
  have h := ep_int 0
  rwa [Int.cast_zero] at h

theorem ep_neg (t : ℝ) : (starRingEnd ℂ) (ep t) = ep (-t) := by
  unfold ep
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem ep_sub_int (t : ℝ) (z : ℤ) : ep (t - z) = ep t := by
  rw [sub_eq_add_neg, ep_add, ← Int.cast_neg, ep_int, mul_one]

/-! ### Atoms -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `xᵀ C y` for a rational matrix and real vectors. -/
def qf (C : Matrix ι ι ℚ) (x y : ι → ℝ) : ℝ := ∑ i, ∑ j, x i * ((C i j : ℝ) * y j)

theorem qf_add_left (C : Matrix ι ι ℚ) (x x' y : ι → ℝ) :
    qf C (x + x') y = qf C x y + qf C x' y := by
  unfold qf
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  show (x i + x' i) * _ = _
  ring

theorem qf_add_right (C : Matrix ι ι ℚ) (x y y' : ι → ℝ) :
    qf C x (y + y') = qf C x y + qf C x y' := by
  unfold qf
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  show x i * ((C i j : ℝ) * (y j + y' j)) = _
  ring

theorem qf_sub_right (C : Matrix ι ι ℚ) (x y y' : ι → ℝ) :
    qf C x (y - y') = qf C x y - qf C x y' := by
  have h := qf_add_right C x (y - y') y'
  rw [sub_add_cancel] at h
  linarith

theorem qf_neg (C : Matrix ι ι ℚ) (x y : ι → ℝ) : qf (-C) x y = -qf C x y := by
  unfold qf
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  show x i * ((((-C) i j : ℚ)) * y j) = -(x i * ((C i j : ℝ) * y j))
  have e : (-C) i j = -(C i j) := rfl
  rw [e, Rat.cast_neg]
  ring

/-- Lattice points as real vectors. -/
def lat (n : ι → ℤ) : ι → ℝ := fun i => (n i : ℝ)

theorem lat_add (n m : ι → ℤ) : lat (n + m) = lat n + lat m := by
  funext i
  show ((n i + m i : ℤ) : ℝ) = (n i : ℝ) + (m i : ℝ)
  push_cast
  rfl

/-- One summand at horizontal position `u`. -/
def termU (χ : (ι → ℝ) → ℂ) (C : Matrix ι ι ℚ) (u : ι → ℝ) (n : ι → ℤ) : ℂ :=
  χ (u - lat n) * ep (qf C u (u - lat n))

/-- Data of a quadratic chart atom, Definition 4.1. -/
structure Atom (ι : Type*) [Fintype ι] where
  lam : ℝ
  β : ℝ
  θ : ι → ℝ
  C : Matrix ι ι ℚ
  χ : (ι → ℝ) → ℂ
  c : ℂ

/-- The horizontal position `θ y`. -/
def Atom.hv (a : Atom ι) (y : ℝ) : ι → ℝ := fun i => a.θ i * y

/-- The atom as a function. -/
def Atom.eval (a : Atom ι) (y : ℝ) : ℂ :=
  a.c * ep (a.lam * y ^ 2 + a.β * y) * ∑' n, termU a.χ a.C (a.hv y) n

/-- The amplitude vanishes outside the cube of radius `R`. -/
def Supp (χ : (ι → ℝ) → ℂ) (R : ℝ) : Prop := ∀ x, χ x ≠ 0 → ∀ i, |x i| ≤ R

/-- The lattice points within distance `R` of `u`. -/
def box (u : ι → ℝ) (R : ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Icc ⌈u i - R⌉ ⌊u i + R⌋

theorem term_support {χ : (ι → ℝ) → ℂ} {R : ℝ} (hχ : Supp χ R) (C : Matrix ι ι ℚ)
    (u : ι → ℝ) (n : ι → ℤ) (hn : n ∉ box u R) : termU χ C u n = 0 := by
  by_contra h
  apply hn
  have h1 : χ (u - lat n) ≠ 0 := by
    intro h0
    apply h
    unfold termU
    rw [h0, zero_mul]
  refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ⟨?_, ?_⟩
  · have h2 := abs_le.mp (hχ _ h1 i)
    have h3 : (u - lat n) i = u i - (n i : ℝ) := rfl
    rw [h3] at h2
    exact Int.ceil_le.mpr (by linarith [h2.2])
  · have h2 := abs_le.mp (hχ _ h1 i)
    have h3 : (u - lat n) i = u i - (n i : ℝ) := rfl
    rw [h3] at h2
    exact Int.le_floor.mpr (by linarith [h2.1])

theorem summable_term {χ : (ι → ℝ) → ℂ} {R : ℝ} (hχ : Supp χ R) (C : Matrix ι ι ℚ)
    (u : ι → ℝ) : Summable fun n => ‖termU χ C u n‖ :=
  summable_of_ne_finset_zero (s := box u R) fun n hn => by
    rw [term_support hχ C u n hn, norm_zero]

/-- The series is a finite sum. -/
theorem tsum_term {χ : (ι → ℝ) → ℂ} {R : ℝ} (hχ : Supp χ R) (C : Matrix ι ι ℚ)
    (u : ι → ℝ) : ∑' n, termU χ C u n = ∑ n ∈ box u R, termU χ C u n :=
  tsum_eq_sum fun n hn => term_support hχ C u n hn

/-! ### Conjugation -/

def Atom.conj (a : Atom ι) : Atom ι :=
  { lam := -a.lam, β := -a.β, θ := a.θ, C := -a.C,
    χ := fun x => (starRingEnd ℂ) (a.χ x), c := (starRingEnd ℂ) a.c }

/-- **Lemma 4.2, conjugation.** -/
theorem eval_conj (a : Atom ι) (y : ℝ) : (starRingEnd ℂ) (a.eval y) = a.conj.eval y := by
  have hterm : ∀ n, (starRingEnd ℂ) (termU a.χ a.C (a.hv y) n) =
      termU a.conj.χ a.conj.C (a.conj.hv y) n := by
    intro n
    unfold termU
    rw [map_mul, ep_neg]
    show _ = (starRingEnd ℂ) (a.χ (a.hv y - lat n)) *
      ep (qf (-a.C) (a.hv y) (a.hv y - lat n))
    rw [qf_neg]
  unfold Atom.eval
  rw [map_mul, map_mul, ep_neg, Complex.conj_tsum]
  rw [tsum_congr hterm]
  show (starRingEnd ℂ) a.c * ep (-(a.lam * y ^ 2 + a.β * y)) * _ =
    (starRingEnd ℂ) a.c * ep (-a.lam * y ^ 2 + -a.β * y) * _
  have e : -(a.lam * y ^ 2 + a.β * y) = -a.lam * y ^ 2 + -a.β * y := by ring
  rw [e]

/-! ### Rescaling -/

def Atom.scale (s : ℝ) (a : Atom ι) : Atom ι :=
  { a with lam := s ^ 2 * a.lam, β := s * a.β, θ := fun i => s * a.θ i }

/-- **Lemma 4.2, rescaling** (only the unrestricted parameters change). -/
theorem eval_scale (s : ℝ) (a : Atom ι) (y : ℝ) : (a.scale s).eval y = a.eval (s * y) := by
  have hv : (a.scale s).hv y = a.hv (s * y) := by
    funext i
    show s * a.θ i * y = a.θ i * (s * y)
    ring
  unfold Atom.eval
  rw [hv]
  show a.c * ep (s ^ 2 * a.lam * y ^ 2 + s * a.β * y) * _ =
    a.c * ep (a.lam * (s * y) ^ 2 + a.β * (s * y)) * _
  have e : s ^ 2 * a.lam * y ^ 2 + s * a.β * y = a.lam * (s * y) ^ 2 + a.β * (s * y) := by ring
  rw [e]

/-! ### Translation -/

section Translate

variable (a : Atom ι) (h : ℝ) (P : ℕ)

/-- `k = ⌊θh / P⌋`, so that `m₀ = P k`. -/
def kk : ι → ℤ := fun i => ⌊a.θ i * h / P⌋

/-- `m₀ ∈ P ℤ^ι`. -/
def m0 : ι → ℝ := fun i => (P : ℝ) * (kk a h P i : ℝ)

/-- `a₀ = θh - m₀`. -/
def a0 : ι → ℝ := fun i => a.θ i * h - m0 a h P i

theorem a0_bounds (hP : 0 < P) (i : ι) : 0 ≤ a0 a h P i ∧ a0 a h P i < P := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 : ((kk a h P i : ℤ) : ℝ) ≤ a.θ i * h / P := Int.floor_le _
  have h2 : a.θ i * h / P < ((kk a h P i : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : (P : ℝ) * (kk a h P i : ℝ) ≤ a.θ i * h := by
    rw [le_div_iff₀ hP'] at h1
    linarith
  have h4 : a.θ i * h < (P : ℝ) * (kk a h P i : ℝ) + P := by
    rw [div_lt_iff₀ hP'] at h2
    linarith
  unfold a0 m0
  constructor <;> linarith

/-- The linear coefficient `θ·(C a₀) + m₀·(C θ)` that joins `β`. -/
def lin : ℝ := qf a.C a.θ (a0 a h P) + qf a.C (m0 a h P) a.θ

/-- The translated atom. -/
def Atom.translate : Atom ι :=
  { lam := a.lam
    β := a.β + 2 * a.lam * h + lin a h P
    θ := a.θ
    C := a.C
    χ := fun w => a.χ (w + a0 a h P) * ep (qf a.C (a0 a h P) (w + a0 a h P))
    c := a.c * ep (a.lam * h ^ 2 + a.β * h + qf a.C (m0 a h P) (a0 a h P)) }

variable {a h P}

theorem qf_smul_left (C : Matrix ι ι ℚ) (t : ℝ) (x y : ι → ℝ) :
    qf C (fun i => x i * t) y = t * qf C x y := by
  unfold qf
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem qf_smul_right (C : Matrix ι ι ℚ) (t : ℝ) (x y : ι → ℝ) :
    qf C x (fun j => y j * t) = t * qf C x y := by
  unfold qf
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- The pairing of `m₀ ∈ P ℤ^ι` with a lattice point is an integer. -/
theorem qf_m0_int (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * a.C i j = z) (n : ι → ℤ) :
    ∃ z : ℤ, qf a.C (m0 a h P) (lat n) = z := by
  choose z hz using hC
  refine ⟨∑ i, ∑ j, kk a h P i * (z i j * n j), ?_⟩
  push_cast
  unfold qf m0 lat
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : ((z i j : ℤ) : ℝ) = (P : ℝ) * (a.C i j : ℝ) := by
    have e1 : ((z i j : ℤ) : ℚ) = (P : ℚ) * a.C i j := (hz i j).symm
    have e2 : (((z i j : ℤ) : ℚ) : ℝ) = (((P : ℚ) * a.C i j : ℚ) : ℝ) := by rw [e1]
    rw [Rat.cast_intCast] at e2
    rw [e2, Rat.cast_mul, Rat.cast_natCast]
  rw [e]
  ring

/-- **Lemma 4.2, translation.**  If `P C` is integral, translating the argument by `h`
gives an atom with the same `θ`, `C`, `λ`; the change is in `β`, in the constant, and in the
amplitude, which is shifted by the bounded vector `a₀` (`0 ≤ a₀ < P`). -/
theorem eval_translate (hP : 0 < P) (hC : ∀ i j, ∃ z : ℤ, (P : ℚ) * a.C i j = z) (y : ℝ) :
    a.eval (y + h) = (a.translate h P).eval y := by
  set u := a.hv y with hu
  set A0 := a0 a h P with hA0
  set M0 := m0 a h P with hM0
  have hshift : a.hv (y + h) = u + M0 + A0 := by
    funext i
    show a.θ i * (y + h) = a.θ i * y + m0 a h P i + (a.θ i * h - m0 a h P i)
    ring
  have hM0lat : M0 = lat fun i => (P : ℤ) * kk a h P i := by
    funext i
    show (P : ℝ) * (kk a h P i : ℝ) = (((P : ℤ) * kk a h P i : ℤ) : ℝ)
    push_cast
    rfl
  -- one summand, after reindexing `n = n' + P k`
  have hterm : ∀ n : ι → ℤ, termU a.χ a.C (u + M0 + A0) (n + fun i => (P : ℤ) * kk a h P i) =
      termU (a.translate h P).χ a.C u n *
        ep (qf a.C u A0 + qf a.C M0 u) * ep (qf a.C M0 A0) := by
    intro n
    have e1 : u + M0 + A0 - lat (n + fun i => (P : ℤ) * kk a h P i) = (u - lat n) + A0 := by
      rw [lat_add, ← hM0lat]
      abel
    obtain ⟨z, hz⟩ := qf_m0_int (a := a) (h := h) hC n
    have e2 : qf a.C (u + M0 + A0) ((u - lat n) + A0) =
        qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u) + qf a.C M0 A0 +
          qf a.C A0 ((u - lat n) + A0) - (z : ℝ) := by
      rw [← hz]
      simp only [qf_add_left, qf_add_right, qf_sub_right]
      ring
    have e3 : ep (qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u) + qf a.C M0 A0 +
          qf a.C A0 ((u - lat n) + A0) - (z : ℝ)) =
        ep (qf a.C u (u - lat n)) * ep (qf a.C u A0 + qf a.C M0 u) * ep (qf a.C M0 A0) *
          ep (qf a.C A0 ((u - lat n) + A0)) := by
      rw [ep_sub_int,
        ep_add (qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u) + qf a.C M0 A0)
          (qf a.C A0 ((u - lat n) + A0)),
        ep_add (qf a.C u (u - lat n) + (qf a.C u A0 + qf a.C M0 u)) (qf a.C M0 A0),
        ep_add (qf a.C u (u - lat n)) (qf a.C u A0 + qf a.C M0 u)]
    unfold termU
    rw [e1, e2, e3]
    show a.χ (u - lat n + A0) * (ep (qf a.C u (u - lat n)) * ep (qf a.C u A0 + qf a.C M0 u) *
        ep (qf a.C M0 A0) * ep (qf a.C A0 ((u - lat n) + A0))) =
      (a.χ (u - lat n + A0) * ep (qf a.C A0 (u - lat n + A0))) *
        ep (qf a.C u (u - lat n)) * ep (qf a.C u A0 + qf a.C M0 u) * ep (qf a.C M0 A0)
    ring
  have hsum : ∑' n, termU a.χ a.C (a.hv (y + h)) n =
      (∑' n, termU (a.translate h P).χ a.C u n) *
        (ep (qf a.C u A0 + qf a.C M0 u) * ep (qf a.C M0 A0)) := by
    rw [hshift, ← Equiv.tsum_eq (Equiv.addRight fun i => (P : ℤ) * kk a h P i)
      (termU a.χ a.C (u + M0 + A0))]
    rw [← tsum_mul_right]
    refine tsum_congr fun n => ?_
    show termU a.χ a.C (u + M0 + A0) (n + fun i => (P : ℤ) * kk a h P i) = _
    rw [hterm n, mul_assoc]
  -- the linear phase
  have hlin : qf a.C u A0 + qf a.C M0 u = lin a h P * y := by
    have e1 : qf a.C u A0 = y * qf a.C a.θ A0 := qf_smul_left a.C y a.θ A0
    have e2 : qf a.C M0 u = y * qf a.C M0 a.θ := qf_smul_right a.C y M0 a.θ
    unfold lin
    rw [← hA0, ← hM0, e1, e2]
    ring
  unfold Atom.eval
  rw [hsum, hlin]
  show a.c * ep (a.lam * (y + h) ^ 2 + a.β * (y + h)) * _ =
    (a.c * ep (a.lam * h ^ 2 + a.β * h + qf a.C M0 A0)) *
      ep (a.lam * y ^ 2 + (a.β + 2 * a.lam * h + lin a h P) * y) *
        ∑' n, termU (a.translate h P).χ a.C u n
  have e3 : a.lam * (y + h) ^ 2 + a.β * (y + h) =
      (a.lam * y ^ 2 + (a.β + 2 * a.lam * h) * y) + (a.lam * h ^ 2 + a.β * h) := by ring
  have e4 : a.lam * y ^ 2 + (a.β + 2 * a.lam * h + lin a h P) * y =
      (a.lam * y ^ 2 + (a.β + 2 * a.lam * h) * y) + lin a h P * y := by ring
  rw [e3, e4, ep_add (a.lam * y ^ 2 + (a.β + 2 * a.lam * h) * y) (a.lam * h ^ 2 + a.β * h),
    ep_add (a.lam * h ^ 2 + a.β * h) (qf a.C M0 A0),
    ep_add (a.lam * y ^ 2 + (a.β + 2 * a.lam * h) * y) (lin a h P * y)]
  ring

/-- The translated amplitude: support radius grows by `P`. -/
theorem translate_support (hP : 0 < P) {R : ℝ} (hχ : Supp a.χ R) :
    Supp (a.translate h P).χ (R + P) := by
  intro w hw i
  have h1 : a.χ (w + a0 a h P) ≠ 0 := by
    intro h0
    apply hw
    show a.χ (w + a0 a h P) * _ = 0
    rw [h0, zero_mul]
  have h2 := abs_le.mp (hχ _ h1 i)
  have h3 := a0_bounds a h P hP i
  have h4 : (w + a0 a h P) i = w i + a0 a h P i := rfl
  rw [h4] at h2
  exact abs_le.mpr ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩

/-- The translated amplitude has the same supremum. -/
theorem translate_norm (w : ι → ℝ) :
    ‖(a.translate h P).χ w‖ = ‖a.χ (w + a0 a h P)‖ := by
  show ‖a.χ (w + a0 a h P) * ep _‖ = _
  rw [norm_mul, ep_norm, mul_one]

end Translate

/-! ### Products -/

section Product

/-- The product atom on the direct sum of the horizontal coordinates. -/
def Atom.mul (a : Atom ι) (b : Atom κ) : Atom (ι ⊕ κ) :=
  { lam := a.lam + b.lam
    β := a.β + b.β
    θ := Sum.elim a.θ b.θ
    C := Matrix.fromBlocks a.C 0 0 b.C
    χ := fun x => a.χ (fun i => x (Sum.inl i)) * b.χ (fun j => x (Sum.inr j))
    c := a.c * b.c }

theorem qf_blocks (C : Matrix ι ι ℚ) (D : Matrix κ κ ℚ) (x y : ι ⊕ κ → ℝ) :
    qf (Matrix.fromBlocks C 0 0 D) x y =
      qf C (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i)) +
        qf D (fun j => x (Sum.inr j)) (fun j => y (Sum.inr j)) := by
  unfold qf
  rw [Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sum_type]
    have h0 : ∑ j : κ, x (Sum.inl i) *
        (((Matrix.fromBlocks C 0 0 D) (Sum.inl i) (Sum.inr j) : ℚ) * y (Sum.inr j)) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Rat.cast_zero, zero_mul, mul_zero]
    rw [h0, add_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.fromBlocks_apply₁₁]
  · refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sum_type]
    have h0 : ∑ j : ι, x (Sum.inr i) *
        (((Matrix.fromBlocks C 0 0 D) (Sum.inr i) (Sum.inl j) : ℚ) * y (Sum.inl j)) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Rat.cast_zero, zero_mul, mul_zero]
    rw [h0, zero_add]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.fromBlocks_apply₂₂]

/-- **Lemma 4.2, products.**  For compactly supported amplitudes, the product of two atoms
is the atom of the direct sum. -/
theorem eval_mul (a : Atom ι) (b : Atom κ) {R S : ℝ} (ha : Supp a.χ R) (hb : Supp b.χ S)
    (y : ℝ) : a.eval y * b.eval y = (a.mul b).eval y := by
  set e := Equiv.sumArrowEquivProdArrow ι κ ℤ
  have hterm : ∀ n : ι ⊕ κ → ℤ, termU (a.mul b).χ (a.mul b).C ((a.mul b).hv y) n =
      termU a.χ a.C (a.hv y) (e n).1 * termU b.χ b.C (b.hv y) (e n).2 := by
    intro n
    have e1 : (fun i => ((a.mul b).hv y - lat n) (Sum.inl i)) = a.hv y - lat (e n).1 := rfl
    have e2 : (fun j => ((a.mul b).hv y - lat n) (Sum.inr j)) = b.hv y - lat (e n).2 := rfl
    have e3 : (fun i => (a.mul b).hv y (Sum.inl i)) = a.hv y := rfl
    have e4 : (fun j => (a.mul b).hv y (Sum.inr j)) = b.hv y := rfl
    unfold termU
    show a.χ (fun i => ((a.mul b).hv y - lat n) (Sum.inl i)) *
        b.χ (fun j => ((a.mul b).hv y - lat n) (Sum.inr j)) *
        ep (qf (Matrix.fromBlocks a.C 0 0 b.C) ((a.mul b).hv y) ((a.mul b).hv y - lat n)) = _
    rw [qf_blocks, e1, e2, e3, e4, ep_add (qf a.C (a.hv y) (a.hv y - lat (e n).1))
      (qf b.C (b.hv y) (b.hv y - lat (e n).2))]
    ring
  have hprod := tsum_mul_tsum_of_summable_norm (summable_term ha a.C (a.hv y))
    (summable_term hb b.C (b.hv y))
  unfold Atom.eval
  rw [tsum_congr hterm, Equiv.tsum_eq e (fun z => termU a.χ a.C (a.hv y) z.1 *
    termU b.χ b.C (b.hv y) z.2)]
  rw [← hprod]
  show _ = (a.c * b.c) * ep ((a.lam + b.lam) * y ^ 2 + (a.β + b.β) * y) * _
  have e5 : (a.lam + b.lam) * y ^ 2 + (a.β + b.β) * y =
      (a.lam * y ^ 2 + a.β * y) + (b.lam * y ^ 2 + b.β * y) := by ring
  rw [e5, ep_add (a.lam * y ^ 2 + a.β * y) (b.lam * y ^ 2 + b.β * y)]
  ring

/-- The product amplitude is supported in the larger cube. -/
theorem mul_support (a : Atom ι) (b : Atom κ) {R S : ℝ} (ha : Supp a.χ R) (hb : Supp b.χ S) :
    Supp (a.mul b).χ (max R S) := by
  intro x hx i
  have h1 : a.χ (fun i => x (Sum.inl i)) ≠ 0 := by
    intro h0
    apply hx
    show a.χ _ * b.χ _ = 0
    rw [h0, zero_mul]
  have h2 : b.χ (fun j => x (Sum.inr j)) ≠ 0 := by
    intro h0
    apply hx
    show a.χ _ * b.χ _ = 0
    rw [h0, mul_zero]
  rcases i with i | j
  · exact (ha _ h1 i).trans (le_max_left _ _)
  · exact (hb _ h2 j).trans (le_max_right _ _)

end Product

/-! ### The period clearing the denominators -/

/-- A period `P ≤ H^(d²)` with `P C` integral, for `C` of height at most `H`. -/
theorem exists_period {C : Matrix ι ι ℚ} {H : ℕ} (hC : ∀ i j, Cramer.BH H (C i j)) :
    ∃ P : ℕ, 0 < P ∧ P ≤ H ^ Fintype.card (ι × ι) ∧ ∀ i j, ∃ z : ℤ, (P : ℚ) * C i j = z := by
  obtain ⟨D, w, hD, hDH, hDw, _⟩ :=
    Cramer.clear_denoms (I := ι × ι) (v := fun p => C p.1 p.2) (fun p => hC p.1 p.2)
  exact ⟨D, hD, hDH, fun i j => ⟨w (i, j), hDw (i, j)⟩⟩

end

end OpenAI086.Manuscript.Chart

#print axioms OpenAI086.Manuscript.Chart.eval_translate
#print axioms OpenAI086.Manuscript.Chart.eval_mul
