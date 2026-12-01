import OpenAI086.Section04_QuadraticCharts.PolarProjector
import OpenAI086.PaperProofs.PaperProgressionSeparationAlgebra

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
