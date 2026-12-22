import OpenAI086.Compat
import Mathlib
import OpenAI086.PaperProofs.PaperSeparatedRows

/-! Lemma 8.7 and Proposition 8.9: the actual affine derivative test in
(22), PRE connectivity, and projection leakage from small cross pairings.
The integration-by-parts estimate and Fourier series construction are
separate analytic obligations. -/
namespace OpenAI086

/-- Affine derivative of a difference of two quadratic modes, with a
fixed rational-frequency witness shift. -/
def v22ModeDerivative (lam γ shift x : ℝ) : ℝ := 2*lam*x+γ+shift

theorem v22_affine_derivative_variation (lam γ shift x y R : ℝ)
    (hxy : |x-y| ≤ R) :
    |v22ModeDerivative lam γ shift x-v22ModeDerivative lam γ shift y| ≤ 2*|lam|*R := by
  have he : v22ModeDerivative lam γ shift x-v22ModeDerivative lam γ shift y = 2*lam*(x-y) := by
    unfold v22ModeDerivative; ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hxy (by positivity)

/-- Nonadjacency supplies one large derivative value. The slope
oscillation bound then makes it large everywhere on the cell. -/
theorem v22_derivative_uniform_lower (lam γ shift x y R A : ℝ)
    (hxy : |x-y| ≤ R) (hlarge : A < |v22ModeDerivative lam γ shift y|)
    (hsmall : 2*|lam|*R ≤ A/2) : A/2 < |v22ModeDerivative lam γ shift x| := by
  have hv := (v22_affine_derivative_variation lam γ shift x y R hxy).trans hsmall
  have he : v22ModeDerivative lam γ shift y = v22ModeDerivative lam γ shift x -
    (v22ModeDerivative lam γ shift x-v22ModeDerivative lam γ shift y) := by ring
  have ht : |v22ModeDerivative lam γ shift y| ≤ |v22ModeDerivative lam γ shift x|+
    |v22ModeDerivative lam γ shift x-v22ModeDerivative lam γ shift y| := by
    conv_lhs => rw [he]
    exact v24_abs_sub_le _ _
  linarith

/-- Equation (22), with the shift set representing n·ϑ/L_h and the
cell an arbitrary subset of the real line. -/
def v22PreEdge {M : Type*} (J : Set ℝ) (shifts : Set ℝ) (A : ℝ)
    (lam γ : M → ℝ) (m m' : M) : Prop :=
  ∃ s ∈ shifts, ∀ x ∈ J, |v22ModeDerivative (lam m-lam m') (γ m-γ m') s x| ≤ A

/-- Old witnesses persist when the shift set grows, the cell shrinks,
and the graph threshold increases. -/
theorem v22_pre_edge_persistent {M : Type*} (J K shifts shifts' : Set ℝ)
    (A B : ℝ) (lam γ : M → ℝ) (m m' : M)
    (hJ : K ⊆ J) (hs : shifts ⊆ shifts') (hA : A ≤ B)
    (h : v22PreEdge J shifts A lam γ m m') : v22PreEdge K shifts' B lam γ m m' := by
  rcases h with ⟨s, hs', hbound⟩
  exact ⟨s, hs hs', fun x hx => (hbound x (hJ hx)).trans hA⟩

/-- Different connected components have no edge. This is stated on the
actual relation rather than an assumed component-number array. -/
theorem v22_pre_no_edge_between_components {M : Type*} (edge : M → M → Prop)
    (m m' : M) (h : ¬ Relation.ReflTransGen edge m m') : ¬ edge m m' := by
  intro he
  exact h (Relation.ReflTransGen.single he)

/-- Duality proof for a projection leakage bound. The hypothesis is a
bound on pairings with the range, not a bound on the projected norm. -/
theorem v22_projection_leakage {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (P : X →+ X) (z : X) (ε : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ u v, inner ℝ (P u) v = inner ℝ u (P v))
    (hi : ∀ x, P (P x) = P x)
    (hpair : ∀ w, P w = w → |inner ℝ z w| ≤ ε*‖w‖) : ‖P z‖ ≤ ε := by
  have hp := hpair (P z) (hi z)
  have he : inner ℝ z (P z) = ‖P z‖^2 := by
    calc
      _ = inner ℝ z (P (P z)) := by rw [hi]
      _ = inner ℝ (P z) (P z) := (hs z (P z)).symm
      _ = _ := real_inner_self_eq_norm_sq _
  rw [he, abs_of_nonneg (sq_nonneg _)] at hp
  by_contra! hn
  have hpos : 0 < ‖P z‖ := lt_of_le_of_lt hε hn
  nlinarith [mul_pos hpos (sub_pos.mpr hn)]

/-- Sum Fourier head contributions plus the tail, with the paper's
absolute-coefficient-sum bound. This does not assert the derivative
integral estimate used to establish hmode. -/
theorem v22_fourier_pair_budget {I : Type*} [Fintype I]
    (c mode : I → ℂ) (tail : ℂ) (B A ε : ℝ) (hA : 0 ≤ A)
    (hcoeff : (∑ i, ‖c i‖) ≤ B) (hmode : ∀ i, ‖mode i‖ ≤ A)
    (htail : ‖tail‖ ≤ ε) : ‖(∑ i, c i*mode i)+tail‖ ≤ B*A+ε := by
  calc
    _ ≤ ‖∑ i, c i*mode i‖+‖tail‖ := norm_add_le _ _
    _ ≤ (∑ i, ‖c i*mode i‖)+‖tail‖ := add_le_add_left (norm_sum_le _ _) _
    _ ≤ (∑ i, ‖c i‖*A)+ε := by
      apply add_le_add _ htail
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hmode i) (norm_nonneg _)
    _ = (∑ i, ‖c i‖)*A+ε := by rw [Finset.sum_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hcoeff hA) _

end OpenAI086

namespace OpenAI086

/-- Equation (22): every PRE path on a retained cell is also a CURRENT
path on that cell, when the CURRENT threshold is at least the PRE one.
The two graphs use the same shift set and frozen mode list. -/
theorem v227_pre_path_current {M : Type*} (J shifts : Set ℝ) (A B : ℝ)
    (lam γ : M → ℝ) (hAB : A ≤ B) {m m' : M}
    (h : Relation.ReflTransGen (v22PreEdge J shifts A lam γ) m m') :
    Relation.ReflTransGen (v22PreEdge J shifts B lam γ) m m' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih =>
      exact ih.tail (v22_pre_edge_persistent J J shifts shifts A B lam γ _ _
        (fun _ hx => hx) (fun _ hx => hx) hAB he)

/-- Taking the primary-label image of the actual graph component preserves
PRE ⊆ CURRENT, including at the final spatial position of a chain.
The inequality of the two thresholds follows from the block radii. -/
theorem v227_pre_primary_subset_current {M V : Type*} (J shifts : Set ℝ)
    (A B : ℝ) (lam γ : M → ℝ) (primary : M → V) (m : M) (hAB : A ≤ B) :
    primary '' {u | Relation.ReflTransGen (v22PreEdge J shifts A lam γ) m u} ⊆
    primary '' {u | Relation.ReflTransGen (v22PreEdge J shifts B lam γ) m u} := by
  rintro v ⟨u, hu, rfl⟩
  exact ⟨u, v227_pre_path_current J shifts A B lam γ hAB hu, rfl⟩

/-- A positive smaller CURRENT radius gives the larger CURRENT threshold
in the exact radius convention of Equation (22). -/
theorem v227_current_threshold (Ξ rv rt : ℝ) (hΞ : 0 ≤ Ξ)
    (ht : 0 < rt) (htr : rt ≤ rv) : Ξ / rv ≤ Ξ / rt := by
  have hv : 0 < rv := ht.trans_le htr
  apply (div_le_div_iff₀ hv ht).mpr
  exact mul_le_mul_of_nonneg_left htr hΞ

/-- Actual primary inclusion using the paper's two radii. No extra terminal
inclusion assumption is required at a block where (22) is instantiated. -/
theorem v227_pre_primary_subset_current_radii {M V : Type*} (J shifts : Set ℝ)
    (Ξ rv rt : ℝ) (lam γ : M → ℝ) (primary : M → V) (m : M)
    (hΞ : 0 ≤ Ξ) (ht : 0 < rt) (htr : rt ≤ rv) :
    primary '' {u | Relation.ReflTransGen (v22PreEdge J shifts (Ξ / rv) lam γ) m u} ⊆
    primary '' {u | Relation.ReflTransGen (v22PreEdge J shifts (Ξ / rt) lam γ) m u} :=
  v227_pre_primary_subset_current J shifts _ _ lam γ primary m
    (v227_current_threshold Ξ rv rt hΞ ht htr)

end OpenAI086
