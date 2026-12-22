import OpenAI086.Manuscript.Lemma42

/-!
# Lemma 4.9, last step (p. 25): the exact floor interpolation

Given a sampled chart atom `a` (Definition 4.1, `Chart.Atom`), a cutoff `η` supported in `(0, 1)`
and a partition of unity `∑_ℓ ρ₀(r − ℓ) = 1`, the paper puts `α = 2λ + θᵀCθ`,

  `χ̃(w, h, r) = χ(w − θh) η(h) ρ₀(r) e(−hθᵀCw + (λ + θᵀCθ)h² − βh)`,

and the atom in the enlarged chart `(w, h, r)` with `Θ = (θ, 1, α)` and the new matrix entry `−1`:

  `A(v) = c e(λv² + βv) ∑_{n,m,ℓ} χ̃(θv − n, v − m, αv − ℓ) e((θv)ᵀC(θv − n) − αv(v − m))`.

`floorAtom_eq` is **the exact identity `A(v) = η({v}) a(⌊v⌋)`**:

* the `ℓ`-sum is one (partition of unity);
* the support of `η` forces `m = ⌊v⌋`;
* with `h = v − ⌊v⌋`, `w = θv − n`, the amplitude is `χ(θ⌊v⌋ − n)` and the phase is
  `λm² + βm + (θm)ᵀC(θm − n)` (`floor_phase`, a polynomial identity).

Writing `A` as a chart atom of the enlarged dimension is bookkeeping (the quadratic form
`(Θv)ᵀ C̃ (Θv − (n,m,ℓ))` is `(θv)ᵀC(θv − n) − αv(v − m)`), not repeated here.
-/

namespace OpenAI086.Manuscript.Chart

open Finset Complex
open scoped Classical Real

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- `α = 2λ + θᵀCθ`. -/
def alph (a : Atom ι) : ℝ := 2 * a.lam + qf a.C a.θ a.θ

/-- The enlarged amplitude `χ̃(w, h, r)`. -/
def chiT (a : Atom ι) (η ρ₀ : ℝ → ℂ) (w : ι → ℝ) (h r : ℝ) : ℂ :=
  a.χ (w - fun i => a.θ i * h) * η h * ρ₀ r *
    ep (-h * qf a.C a.θ w + (a.lam + qf a.C a.θ a.θ) * h ^ 2 - a.β * h)

/-- The interpolating atom `A(v)`. -/
def floorAtom (a : Atom ι) (η ρ₀ : ℝ → ℂ) (v : ℝ) : ℂ :=
  a.c * ep (a.lam * v ^ 2 + a.β * v) *
    ∑' n : ι → ℤ, ∑' m : ℤ, ∑' ℓ : ℤ,
      chiT a η ρ₀ (a.hv v - lat n) (v - m) (alph a * v - ℓ) *
        ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m))

theorem ep3 (x y z : ℝ) : ep (x + y + z) = ep x * ep y * ep z := by
  rw [ep_add, ep_add]

/-- **The phase identity** (with `h = v − m`, `w = θv − n`). -/
theorem floor_phase (a : Atom ι) (n : ι → ℤ) (v m : ℝ) :
    a.lam * v ^ 2 + a.β * v +
        (-(v - m) * qf a.C a.θ (a.hv v - lat n) + (a.lam + qf a.C a.θ a.θ) * (v - m) ^ 2 -
          a.β * (v - m)) +
        (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m)) =
      a.lam * m ^ 2 + a.β * m + qf a.C (a.hv m) (a.hv m - lat n) := by
  have hq1 : ∀ t : ℝ, qf a.C a.θ (a.hv t - lat n) = t * qf a.C a.θ a.θ - qf a.C a.θ (lat n) :=
    fun t => by
      rw [qf_sub_right]
      unfold Atom.hv
      rw [qf_smul_right]
  have hq2 : ∀ t : ℝ, qf a.C (a.hv t) (a.hv t - lat n) = t * qf a.C a.θ (a.hv t - lat n) :=
    fun t => by
      unfold Atom.hv
      rw [qf_smul_left]
  rw [hq2 v, hq2 m, hq1 v, hq1 m]
  unfold alph
  ring

/-- The amplitude argument: `(θv − n) − θ(v − m) = θm − n`. -/
theorem floor_arg (a : Atom ι) (n : ι → ℤ) (v m : ℝ) :
    (a.hv v - lat n) - (fun i => a.θ i * (v - m)) = a.hv m - lat n := by
  funext i
  simp only [Atom.hv, Pi.sub_apply]
  ring

/-- **The exact floor interpolation** `A(v) = η({v}) a(⌊v⌋)`. -/
theorem floorAtom_eq (a : Atom ι) {η ρ₀ : ℝ → ℂ} (hη : ∀ h, η h ≠ 0 → 0 < h ∧ h < 1)
    (hρ : ∀ r, ∑' ℓ : ℤ, ρ₀ (r - ℓ) = 1) (v : ℝ) :
    floorAtom a η ρ₀ v = η (Int.fract v) * a.eval (⌊v⌋ : ℝ) := by
  -- the summand without `ρ₀`
  set Q : (ι → ℤ) → ℤ → ℂ := fun n m =>
    a.χ ((a.hv v - lat n) - fun i => a.θ i * (v - m)) * η (v - m) *
      ep (-(v - m) * qf a.C a.θ (a.hv v - lat n) + (a.lam + qf a.C a.θ a.θ) * (v - m) ^ 2 -
        a.β * (v - m)) *
      ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m)) with hQ
  -- the `ℓ`-sum is one
  have hl : ∀ n m, ∑' ℓ : ℤ, chiT a η ρ₀ (a.hv v - lat n) (v - m) (alph a * v - ℓ) *
      ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m)) = Q n m := by
    intro n m
    calc ∑' ℓ : ℤ, chiT a η ρ₀ (a.hv v - lat n) (v - m) (alph a * v - ℓ) *
          ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (v - m))
        = ∑' ℓ : ℤ, ρ₀ (alph a * v - ℓ) * Q n m :=
          tsum_congr fun ℓ => by
            simp only [chiT, hQ]
            ring
      _ = (∑' ℓ : ℤ, ρ₀ (alph a * v - ℓ)) * Q n m := tsum_mul_right
      _ = Q n m := by rw [hρ, one_mul]
  -- only `m = ⌊v⌋` survives
  have hm : ∀ n, ∑' m : ℤ, Q n m = Q n ⌊v⌋ := by
    intro n
    refine tsum_eq_single ⌊v⌋ fun m hm => ?_
    have h0 : η (v - m) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hη _ hne
      apply hm
      rw [eq_comm, Int.floor_eq_iff]
      constructor <;> linarith
    simp only [hQ, h0, mul_zero, zero_mul]
  -- the surviving summand
  have hn : ∀ n, ep (a.lam * v ^ 2 + a.β * v) * Q n ⌊v⌋ =
      η (Int.fract v) * ep (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ)) *
        termU a.χ a.C (a.hv (⌊v⌋ : ℝ)) n := by
    intro n
    have hfr : v - ((⌊v⌋ : ℤ) : ℝ) = Int.fract v := Int.self_sub_floor v
    simp only [hQ, termU]
    rw [floor_arg a n v (⌊v⌋ : ℝ), hfr]
    calc ep (a.lam * v ^ 2 + a.β * v) *
          (a.χ (a.hv (⌊v⌋ : ℝ) - lat n) * η (Int.fract v) *
            ep (-(Int.fract v) * qf a.C a.θ (a.hv v - lat n) +
              (a.lam + qf a.C a.θ a.θ) * (Int.fract v) ^ 2 - a.β * (Int.fract v)) *
            ep (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (Int.fract v)))
        = η (Int.fract v) * a.χ (a.hv (⌊v⌋ : ℝ) - lat n) *
            ep (a.lam * v ^ 2 + a.β * v +
              (-(Int.fract v) * qf a.C a.θ (a.hv v - lat n) +
                (a.lam + qf a.C a.θ a.θ) * (Int.fract v) ^ 2 - a.β * (Int.fract v)) +
              (qf a.C (a.hv v) (a.hv v - lat n) - alph a * v * (Int.fract v))) := by
          rw [ep3]
          ring
      _ = η (Int.fract v) * a.χ (a.hv (⌊v⌋ : ℝ) - lat n) *
            ep (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ) +
              qf a.C (a.hv (⌊v⌋ : ℝ)) (a.hv (⌊v⌋ : ℝ) - lat n)) := by
          rw [← hfr, floor_phase a n v (⌊v⌋ : ℝ)]
      _ = η (Int.fract v) * ep (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ)) *
            (a.χ (a.hv (⌊v⌋ : ℝ) - lat n) *
              ep (qf a.C (a.hv (⌊v⌋ : ℝ)) (a.hv (⌊v⌋ : ℝ) - lat n))) := by
          rw [ep_add (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ))]
          ring
  unfold floorAtom Atom.eval
  simp only [hl, hm]
  have hsum : ep (a.lam * v ^ 2 + a.β * v) * ∑' n, Q n ⌊v⌋ =
      η (Int.fract v) * ep (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ)) *
        ∑' n, termU a.χ a.C (a.hv (⌊v⌋ : ℝ)) n :=
    calc _ = ∑' n, ep (a.lam * v ^ 2 + a.β * v) * Q n ⌊v⌋ := tsum_mul_left.symm
      _ = ∑' n, η (Int.fract v) * ep (a.lam * (⌊v⌋ : ℝ) ^ 2 + a.β * (⌊v⌋ : ℝ)) *
            termU a.χ a.C (a.hv (⌊v⌋ : ℝ)) n := tsum_congr hn
      _ = _ := tsum_mul_left
  calc _ = a.c * (ep (a.lam * v ^ 2 + a.β * v) * ∑' n, Q n ⌊v⌋) := mul_assoc _ _ _
    _ = _ := by
        rw [hsum]
        ring

end

end OpenAI086.Manuscript.Chart

#print axioms OpenAI086.Manuscript.Chart.floorAtom_eq
