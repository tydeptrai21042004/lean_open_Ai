import OpenAI086.Manuscript.Lemma62

/-!
# Algebraic identities of Sections 4 and 6

The exact algebra used inside the proofs of Lemmas 4.3, 4.4, 4.5 and 6.1.
Bilinear forms are `TagPath.bf C x y = xᵀ C y` and `TagPath.sk C x y = xᵀ (C - Cᵀ) y`.

* `return_antisymmetry` (p. 17): `h'ᵀΩ(h,m) - hᵀΩ(h',m') = d_{h'}ᵀ A d_h - m'ᵀ A m`.
* `effective_identity` (p. 18): entrywise
  `2Λ + VᵀCV - VᵀA V_f = 2Λ* + V_sᵀ C_sk V_s`, under isotropy of the fast part.
* `sym_split`, `skew_split` (p. 19): the two splittings at the start of Lemma 4.4.
* `alpha_solution`, `progression_identity` (p. 20): the weights `α` of Lemma 4.5 and the
  exact identity that removes the `i`-phase.
* `kappa_identity`, `kappa_ne_zero` (p. 40): `c_i ξ_i ζ_i = -c_j ξ_j ζ_j ≠ 0` (Lemma 6.1).
-/

namespace OpenAI086.Manuscript.Identities

open Finset Matrix TagPath
open scoped Classical

noncomputable section

variable {n : Type*} [Fintype n]

theorem bf_add_left' (C : Matrix n n ℚ) (x y z : n → ℝ) :
    bf C (x + y) z = bf C x z + bf C y z := add_dotProduct _ _ _

theorem bf_add_right' (C : Matrix n n ℚ) (x y z : n → ℝ) :
    bf C x (y + z) = bf C x y + bf C x z := by
  unfold bf
  rw [mulVec_add, dotProduct_add]

/-! ### Lemma 4.3 -/

/-- **Antisymmetrization of two returns** (p. 17).  Here `X = Vh = m + d`, `X' = Vh' =
m' + d'`, and `g = h'ᵀ 2Λ h = hᵀ 2Λ h'` by symmetry of `Λ`. -/
theorem return_antisymmetry (C : Matrix n n ℚ) (g : ℝ) (m d m' d' : n → ℝ) :
    (g + bf C (m' + d') (m + d) - sk C (m' + d') m) -
      (g + bf C (m + d) (m' + d') - sk C (m + d) m') = sk C d' d - sk C m' m := by
  unfold sk
  simp only [bf_add_left', bf_add_right']
  ring

/-- **The effective quadratic identity** (p. 18), entry `(r,s)`, with `p = V e_r`,
`q = V e_s`, fast parts `pf, qf` and slow parts `p - pf, q - qf`. -/
theorem effective_identity (C : Matrix n n ℚ) (L : ℝ) (p q pf qf : n → ℝ)
    (hiso : sk C pf qf = 0) :
    2 * L + bf C p q - sk C p qf =
      2 * (L + 1 / 2 * (1 / 2 * (bf C p q + bf C q p)) +
          1 / 2 * (1 / 2 * sk C pf (q - qf) + 1 / 2 * sk C qf (p - pf))) +
        1 / 2 * sk C (p - pf) (q - qf) := by
  unfold sk at *
  simp only [bf_sub_left, bf_sub_right]
  linear_combination (-1 / 2 : ℝ) * hiso

/-! ### Lemma 4.4 -/

/-- The symmetric splitting `uᵀC_sy(u - n) = ½uᵀC_sy u + ½wᵀC_sy w - ½nᵀC_sy n`. -/
theorem sym_split (C : Matrix n n ℚ) (hs : ∀ x y : n → ℝ, bf C x y = bf C y x)
    (u v : n → ℝ) :
    bf C u (u - v) = 1 / 2 * bf C u u + 1 / 2 * bf C (u - v) (u - v) - 1 / 2 * bf C v v := by
  simp only [bf_sub_left, bf_sub_right]
  rw [hs v u]
  ring

/-- The skew splitting: with `u = u_f + u_s`, `w = w_f + w_s`, `w_s = u_s - P_s n` and
`u_f ⊥ w_f` for the skew form,
`uᵀC_sk w = u_fᵀC_sk u_s - u_fᵀC_sk P_s n + u_sᵀC_sk w`. -/
theorem skew_split (C : Matrix n n ℚ) (uf us wf N : n → ℝ) (hiso : sk C uf wf = 0) :
    sk C (uf + us) (wf + (us - N)) =
      sk C uf us - sk C uf N + sk C us (wf + (us - N)) := by
  unfold sk at *
  simp only [bf_add_left', bf_add_right', bf_sub_left, bf_sub_right]
  linear_combination hiso

/-! ### Lemma 4.5 -/

/-- The weights: `α_i = 1`, `α_k = 0` and `α_a, α_b` solve `Σα = 0`, `Σ jα = 0`. -/
theorem alpha_solution (pi pk pa pb : ℝ) (hab : pa ≠ pb) :
    1 + 0 + (pi - pb) / (pb - pa) + (pa - pi) / (pb - pa) = 0 ∧
      pi * 1 + pk * 0 + pa * ((pi - pb) / (pb - pa)) + pb * ((pa - pi) / (pb - pa)) = 0 := by
  have h : pb - pa ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  constructor
  · first
      | (field_simp; done)
      | (field_simp; ring)
  · first
      | (field_simp; done)
      | (field_simp; ring)

/-- **The identity removing the `i`-phase** (p. 20).  Positions `p_l`, weights `α_l` with
`Σα = 0` and `Σαp = 0`, `S = Σαp²`, points `x + p_l t`, lifts
`d_l = d_a + (p_l - p_a) d + k_l`. -/
theorem progression_identity {ι L : Type*} (s : Finset L) (α p : L → ℝ) (pa x t lam : ℝ)
    (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ) (θ da d : ι → ℝ) (k : L → ι → ℝ)
    (h0 : ∑ l ∈ s, α l = 0) (h1 : ∑ l ∈ s, α l * p l = 0) :
    ∑ l ∈ s, α l * (lam * (x + p l * t) ^ 2 + B ((x + p l * t) • θ) (da + (p l - pa) • d + k l)) =
      (∑ l ∈ s, α l * p l ^ 2) * (lam * t ^ 2 + B (t • θ) d) +
        ∑ l ∈ s, α l * B ((x + p l * t) • θ) (k l) := by
  have e : ∀ l, α l * (lam * (x + p l * t) ^ 2 +
      B ((x + p l * t) • θ) (da + (p l - pa) • d + k l)) =
      α l * (lam * x ^ 2 + x * B θ da - pa * x * B θ d) +
        α l * p l * (2 * lam * x * t + t * B θ da + x * B θ d - pa * t * B θ d) +
        α l * p l ^ 2 * (lam * t ^ 2 + t * B θ d) +
        α l * B ((x + p l * t) • θ) (k l) := by
    intro l
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have s1 : ∑ l ∈ s, α l * (lam * x ^ 2 + x * B θ da - pa * x * B θ d) =
      (∑ l ∈ s, α l) * (lam * x ^ 2 + x * B θ da - pa * x * B θ d) := (sum_mul _ _ _).symm
  have s2 : ∑ l ∈ s, α l * p l * (2 * lam * x * t + t * B θ da + x * B θ d - pa * t * B θ d) =
      (∑ l ∈ s, α l * p l) * (2 * lam * x * t + t * B θ da + x * B θ d - pa * t * B θ d) :=
    (sum_mul _ _ _).symm
  have s3 : ∑ l ∈ s, α l * p l ^ 2 * (lam * t ^ 2 + t * B θ d) =
      (∑ l ∈ s, α l * p l ^ 2) * (lam * t ^ 2 + t * B θ d) := (sum_mul _ _ _).symm
  have e2 : B (t • θ) d = t * B θ d := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [sum_congr rfl fun l _ => e l, sum_add_distrib, sum_add_distrib, sum_add_distrib, s1, s2,
    s3, h0, h1, e2]
  ring

/-! ### Lemma 6.1 -/

/-- The coefficients `c = (-1, 3, -3, 1)`. -/
def cc : Fin 4 → ℝ := ![-1, 3, -3, 1]

/-- `ξ_l = (b - l)/(b - a)`. -/
def xi (a b l : Fin 4) : ℝ := (((b : ℕ) : ℝ) - ((l : ℕ) : ℝ)) / (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))

/-- `ζ_l = (l - a)/(b - a)`. -/
def ze (a b l : Fin 4) : ℝ := (((l : ℕ) : ℝ) - ((a : ℕ) : ℝ)) / (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))

theorem cast_ne {a b : Fin 4} (h : a ≠ b) : ((a : ℕ) : ℝ) ≠ ((b : ℕ) : ℝ) := by
  intro e
  exact h (Fin.ext (by exact_mod_cast e))

/-- `Σ_l c_l (b - l)(l - a) = 0`: the three moment identities `Σ c_l l^u = 0`. -/
theorem moment_sum (a b : ℝ) :
    ∑ l : Fin 4, cc l * (b - ((l : ℕ) : ℝ)) * (((l : ℕ) : ℝ) - a) = 0 := by
  have c0 : cc 0 = -1 := rfl
  have c1 : cc 1 = 3 := rfl
  have c2 : cc 2 = -3 := rfl
  have c3 : cc 3 = 1 := rfl
  have v0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Fin.sum_univ_four, c0, c1, c2, c3, v0, v1, v2, v3]
  push_cast
  ring

/-- **Lemma 6.1, the coefficient identity**: `c_i ξ_i ζ_i + c_j ξ_j ζ_j = 0`. -/
theorem kappa_identity (i j a b : Fin 4) (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b)
    (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) :
    cc i * xi a b i * ze a b i + cc j * xi a b j * ze a b j = 0 := by
  have huniv : (univ : Finset (Fin 4)) = {i, j, a, b} := by
    symm
    refine eq_univ_of_card _ ?_
    rw [Fintype.card_fin, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton]
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hij, hia, hib⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hja, hjb⟩
    · simpa using hab
  have hsum := moment_sum ((a : ℕ) : ℝ) ((b : ℕ) : ℝ)
  rw [huniv, sum_insert, sum_insert, sum_insert, sum_singleton] at hsum
  · have hba : ((b : ℕ) : ℝ) - ((a : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr (cast_ne (Ne.symm hab))
    have e : ∀ l : Fin 4, cc l * xi a b l * ze a b l =
        cc l * (((b : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (((l : ℕ) : ℝ) - ((a : ℕ) : ℝ)) /
          (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) ^ 2 := by
      intro l
      unfold xi ze
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [e i, e j, ← add_div]
    have ha0 : cc a * (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) * (((a : ℕ) : ℝ) - ((a : ℕ) : ℝ)) = 0 := by
      rw [sub_self, mul_zero]
    have hb0 : cc b * (((b : ℕ) : ℝ) - ((b : ℕ) : ℝ)) * (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) = 0 := by
      rw [sub_self, mul_zero, zero_mul]
    rw [ha0, hb0, add_zero, add_zero] at hsum
    rw [hsum, zero_div]
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hij, hia, hib⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hja, hjb⟩
  · simpa using hab

theorem cc_ne_zero (l : Fin 4) : cc l ≠ 0 := by
  fin_cases l <;> simp [cc]

/-- `κ = c_i ξ_i ζ_i ≠ 0` for a source slot `i`. -/
theorem kappa_ne_zero (i a b : Fin 4) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    cc i * xi a b i * ze a b i ≠ 0 := by
  have hba : ((b : ℕ) : ℝ) - ((a : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr (cast_ne (Ne.symm hab))
  have h1 : ((b : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr (cast_ne (Ne.symm hib))
  have h2 : ((i : ℕ) : ℝ) - ((a : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr (cast_ne hia)
  unfold xi ze
  exact mul_ne_zero (mul_ne_zero (cc_ne_zero i) (div_ne_zero h1 hba)) (div_ne_zero h2 hba)

end

end OpenAI086.Manuscript.Identities

#print axioms OpenAI086.Manuscript.Identities.progression_identity
#print axioms OpenAI086.Manuscript.Identities.kappa_identity
