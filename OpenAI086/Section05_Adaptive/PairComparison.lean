import OpenAI086.Section05_Adaptive.ChronologicalExpansion

/-! Lemma 5.5: the staggered pair replacement and the exact regrouping of
terminal single-increment terms. The bilinear form is obtained by freezing
two opponents in the local form. The analytic detection inequalities and
integrability needed to construct that bilinear form remain inputs. -/
namespace OpenAI086
open scoped BigOperators

section Remainder
variable {R : Type*} [CommRing R]

theorem v223_one_linear (r : Fin 4 → R) (i : Fin 4) (x : R) :
    v216One r i x = x * v216One r i 1 := by
  fin_cases i <;> simp [v216One,v216Product] <;> ring

/-- All terms containing a single increment in one slot combine to the
whole terminal projection in that slot. The count is four, independent
of the cutoff. -/
theorem v223_remainder_four_slots (f : Fin 4 → R) (slot : ℕ → Fin 4)
    (d : ℕ → R) (N : ℕ) :
    v216Remainder f slot d N = v216Product (v216Residual f slot d N) +
      ∑ i : Fin 4, v216One (v216Residual f slot d N) i
        (f i-v216Residual f slot d N i) := by
  classical
  let r := v216Residual f slot d N
  have he (i : Fin 4) : f i-r i = ∑ u ∈ Finset.range N, if i = slot u then d u else 0 := by
    dsimp [r]
    rw [v216_residual_eq]
    ring
  change v216Product r + (∑ u ∈ Finset.range N, v216One r (slot u) (d u)) = _
  change _ = v216Product r + ∑ i : Fin 4, v216One r i (f i-r i)
  congr 1
  calc
    (∑ u ∈ Finset.range N, v216One r (slot u) (d u)) =
        ∑ u ∈ Finset.range N, d u * v216One r (slot u) 1 := by
      exact Finset.sum_congr rfl (fun u _ => v223_one_linear r (slot u) (d u))
    _ = ∑ u ∈ Finset.range N, ∑ i : Fin 4,
        (if i = slot u then d u else 0)*v216One r i 1 := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_eq_single (slot u)]
      · simp
      · intro j hj hne
        simp [hne]
      · simp
    _ = ∑ i : Fin 4, ∑ u ∈ Finset.range N,
        (if i = slot u then d u else 0)*v216One r i 1 := Finset.sum_comm
    _ = ∑ i : Fin 4, v216One r i (f i-r i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_mul, ← he i]
      exact (v223_one_linear r i (f i-r i)).symm

end Remainder

section Pair
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Replace the more accurate projection first. Its residual is tested
against the older, possibly large projection. The second test uses the
actual normalized input in the other slot. -/
theorem v223_pair_replacement (B : X →ₗ[ℂ] Y →ₗ[ℂ] ℂ)
    (f p : X) (g q : Y) (eOld eNew M : ℝ)
    (hold : ‖B (f-p) g‖ ≤ eOld)
    (hnew : ‖B p (g-q)‖ ≤ eNew*M) :
    ‖B p q-B f g‖ ≤ eOld+eNew*M := by
  have he : B f g-B p q = B (f-p) g+B p (g-q) := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  calc
    ‖B p q-B f g‖ = ‖B f g-B p q‖ := norm_sub_rev _ _
    _ = ‖B (f-p) g+B p (g-q)‖ := by rw [he]
    _ ≤ ‖B (f-p) g‖+‖B p (g-q)‖ := norm_add_le _ _
    _ ≤ eOld+eNew*M := add_le_add hold hnew

/-- A terminal pair of residuals: both tests use the later residual.
The actual input costs one and the earlier projection costs M. -/
theorem v223_terminal_pair (B : X →ₗ[ℂ] Y →ₗ[ℂ] ℂ)
    (f p : X) (g q : Y) (e M : ℝ)
    (hf : ‖B f (g-q)‖ ≤ e) (hp : ‖B p (g-q)‖ ≤ e*M) :
    ‖B (f-p) (g-q)‖ ≤ e*(1+M) := by
  rw [map_sub, LinearMap.sub_apply]
  calc
    _ ≤ ‖B f (g-q)‖+‖B p (g-q)‖ := norm_sub_le _ _
    _ ≤ e+e*M := add_le_add hf hp
    _ = _ := by ring

/-- If every projection/actual pair differs from the same actual pair by
at most e, the difference of two projections on either side costs at
most 4e. This keeps the full-argument cancellation, not groupwise
pair-smallness. -/
theorem v223_double_increment (B : X →ₗ[ℂ] Y →ₗ[ℂ] ℂ)
    (p p' f : X) (q q' g : Y) (e : ℝ)
    (h11 : ‖B p q-B f g‖ ≤ e) (h12 : ‖B p q'-B f g‖ ≤ e)
    (h21 : ‖B p' q-B f g‖ ≤ e) (h22 : ‖B p' q'-B f g‖ ≤ e) :
    ‖B (p-p') (q-q')‖ ≤ 4*e := by
  have he : B (p-p') (q-q') =
      ((B p q-B f g)-(B p q'-B f g))-
      ((B p' q-B f g)-(B p' q'-B f g)) := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  rw [he]
  calc
    _ ≤ ‖(B p q-B f g)-(B p q'-B f g)‖+
        ‖(B p' q-B f g)-(B p' q'-B f g)‖ := norm_sub_le _ _
    _ ≤ (‖B p q-B f g‖+‖B p q'-B f g‖)+
        (‖B p' q-B f g‖+‖B p' q'-B f g‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ (e+e)+(e+e) := add_le_add (add_le_add h11 h12) (add_le_add h21 h22)
    _ = _ := by ring

end Pair
end OpenAI086
