import Mathlib

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.PaperBandTransfer
section

/-! Lemma 6.9, Equation (15): exact outgoing-filter transfer, including
terminal complementary bands. The analytic estimate for far bands remains
separate.  `H` is the bilinear form obtained by fixing the other two slots.
The identity uses no commutation or positivity assumptions. -/
namespace OpenAI086
open scoped BigOperators

/-- For arbitrary finite bands and real weights, subtract the two weighted
forms before taking absolute values. -/
theorem v24_weighted_band_transfer {I J E F : Type*} [Fintype I] [Fintype J]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (H : E →ₗ[ℝ] F →ₗ[ℝ] ℂ) (a : I → E) (c : J → F)
    (u : I → ℝ) (v : J → ℝ) :
    H (∑ i, a i) (∑ j, v j • c j) - H (∑ i, u i • a i) (∑ j, c j) =
      ∑ i, ∑ j, (v j-u i) • H (a i) (c j) := by
  classical
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    sub_smul, Finset.sum_sub_distrib]

/-- The paper's weights include zero for the terminal band `P+1`. -/
def v24BandWeight (P : ℕ) (p : Fin (P+1)) : ℝ :=
  ((P : ℝ) - (p.val : ℝ)) / (P : ℝ)

theorem v24_band_weight_difference (P : ℕ) (p q : Fin (P+1)) :
    v24BandWeight P q - v24BandWeight P p =
      ((p.val : ℝ)-(q.val : ℝ))/(P : ℝ) := by
  unfold v24BandWeight
  rw [← sub_div]
  congr 1
  ring

theorem v24_terminal_band_weight (P : ℕ) : v24BandWeight P (Fin.last P) = 0 := by
  simp [v24BandWeight]

/-- Equation (15) in zero-based indexing. -/
theorem v24_outgoing_band_identity {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (P : ℕ)
    (H : E →ₗ[ℝ] F →ₗ[ℝ] ℂ) (a : Fin (P+1) → E) (c : Fin (P+1) → F) :
    H (∑ i, a i) (∑ j, v24BandWeight P j • c j) -
      H (∑ i, v24BandWeight P i • a i) (∑ j, c j) =
        ∑ i, ∑ j, (((i.val : ℝ)-(j.val : ℝ))/(P : ℝ)) • H (a i) (c j) := by
  rw [v24_weighted_band_transfer]
  simp only [v24_band_weight_difference]

end OpenAI086

end

-- Original module: OpenAI086.PaperBinaryLocalization
section

/-! Proposition 6.8, pp.49–50: exact binary decomposition for a linear
slot, valid at every node with a different linear map and input. A full
color-search construction and analytic error control are still needed. -/
namespace OpenAI086

inductive V27SplitTree (E : Type*) where
  | leaf : E → V27SplitTree E
  | node : V27SplitTree E → V27SplitTree E → V27SplitTree E

namespace V27SplitTree
variable {E : Type*} [AddCommGroup E]

def total : V27SplitTree E → E
  | leaf x => x
  | node l r => l.total+r.total

def leaves : V27SplitTree E → List E
  | leaf x => [x]
  | node l r => l.leaves ++ r.leaves

theorem v27_leaf_sum (T : V27SplitTree E) : T.leaves.sum = T.total := by
  induction T with
  | leaf x => simp [leaves,total]
  | node l r hl hr => simp [leaves,total,List.sum_append,hl,hr]

end V27SplitTree

/-- Split a linear slot into its primal and residual without introducing
an approximation or assuming that Q is idempotent. -/
theorem v27_localization_split {E : Type*} [AddCommGroup E] [Module ℂ E]
    (H : E →ₗ[ℂ] ℂ) (Q : E →ₗ[ℂ] E) (x : E) :
    H x = H (Q x)+H (x-Q x) := by
  rw [map_sub]
  ring

/-- Telescope successive filter insertions, charging only their absolute
errors. No estimate for the remaining main term is hidden in this lemma. -/
theorem v27_localization_error (n : ℕ) (F : ℕ → ℂ) (e : ℕ → ℝ)
    (h : ∀ j < n, ‖F (j+1)-F j‖ ≤ e j) :
    ‖F n-F 0‖ ≤ ∑ j ∈ Finset.range n, e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : ‖F n-F 0‖ ≤ ∑ j ∈ Finset.range n, e j :=
      ih (fun j hj => h j (by omega))
    calc
      _ = ‖(F (n+1)-F n)+(F n-F 0)‖ := by congr 1 <;> abel
      _ ≤ ‖F (n+1)-F n‖+‖F n-F 0‖ := norm_add_le _ _
      _ ≤ _ := by linarith [h n (by omega)]

end OpenAI086

end

-- Original module: OpenAI086.PaperColorEpisodes
section

/-! Lemma 6.3 (pp.42–43): monotone score episodes and deterministic
winner-shift injection in the geometric-delay marking argument.
The probability measure and union bound over path situations remain open. -/
namespace OpenAI086

def v26Marked {V : Type*} (score : V → ℤ) (v : V) (gap : ℤ) : Prop :=
  ∀ w, w ≠ v → score w+gap ≤ score v

theorem v26_marked_unique {V : Type*} (score : V → ℤ) (v w : V) (g : ℤ)
    (hg : 0 < g) (hv : v26Marked score v g) (hw : v26Marked score w g) : v = w := by
  by_contra h
  have h1 := hv w (Ne.symm h)
  have h2 := hw v h
  omega

/-- At a fixed top score, a marked winner cannot change under monotone
competitor scores, even if intermediate times are unmarked. -/
theorem v26_fixed_top_winner {V : Type*} (s t : V → ℤ) (v w : V) (g : ℤ)
    (hg : 0 < g) (hst : ∀ u, s u ≤ t u) (htop : s v = t w)
    (hw : v26Marked t w g) : v = w := by
  by_contra h
  have h1 := hst v
  have h2 := hw v h
  omega

/-- If a winner's margin has failed while its top score stays fixed,
monotonicity prevents its restoration at that top score. -/
theorem v26_mark_failure_persists {V : Type*} (s t : V → ℤ)
    (v w : V) (g : ℤ) (hst : ∀ u, s u ≤ t u)
    (htop : s v = t v) (hw : w ≠ v) (hbad : s v < s w+g) :
    ¬ v26Marked t v g := by
  intro h
  have h1 := h w hw
  have h2 := hst w
  omega

/-- Raising a maximizer's score by the gap produces a marked winner. -/
theorem v26_shift_winner_marked {V : Type*} [DecidableEq V]
    (s : V → ℤ) (v : V) (g : ℤ) (hv : ∀ w, s w ≤ s v) :
    v26Marked (Function.update s v (s v+g)) v g := by
  intro w hw
  rw [Function.update_of_ne hw, Function.update_self]
  exact add_le_add_right (hv w) g

/-- The canonical-winner shift is injective: its image identifies the
raised coordinate, then cancellation recovers every original score. -/
theorem v26_winner_shift_injective {V : Type*} [DecidableEq V]
    (winner : (V → ℤ) → V) (g : ℤ) (hg : 0 < g)
    (hm : ∀ s w, s w ≤ s (winner s)) :
    Function.Injective (fun s : V → ℤ => Function.update s (winner s) (s (winner s)+g)) := by
  intro s t he
  have hs := v26_shift_winner_marked s (winner s) g (hm s)
  have ht := v26_shift_winner_marked t (winner t) g (hm t)
  rw [← he] at ht
  have hw := v26_marked_unique _ _ _ g hg hs ht
  funext w
  have hh := congrFun he w
  rw [← hw] at hh
  by_cases h : w = winner s
  · subst w
    simp only [Function.update_self] at hh
    omega
  · simpa only [Function.update_of_ne h] using hh

end OpenAI086

end

-- Original module: OpenAI086.PaperInverseSeparation
section

/-! Lemma 4.10 (p.26): the separator contradiction and the closure-error
bookkeeping. The Hahn–Banach separator, inverse theorem, and L1 duality
are not constructed here. -/
namespace OpenAI086

/-- The numerical part of the separator argument. `u` denotes U(h), `n`
 denotes ‖h‖₂. Applying the bounded inverse input to σh is explicit. -/
theorem v26_inverse_separator_contradiction
    (σ κ M n u : ℝ) (hσ : 0 < σ) (hκ : 0 < κ) (hM : 0 < M)
    (hn : 1 < n) (hu : σ*n^2 ≤ u) (hbudget : 2*σ ≤ M*κ)
    (hinverse : σ^2 < σ*u → ∃ c : ℝ, κ ≤ σ*c ∧ M*c ≤ 1) : False := by
  have hsq : 1 < n^2 := by
    nlinarith [mul_pos (sub_pos.mpr hn) (by linarith : 0 < n+1)]
  have hσu : σ < u := by
    have hh := mul_lt_mul_of_pos_left hsq hσ
    linarith
  obtain ⟨c, hc, hmc⟩ := hinverse (by
    have hh := mul_lt_mul_of_pos_left hσu hσ
    nlinarith)
  have hc1 := mul_le_mul_of_nonneg_left hc hM.le
  have hc2 := mul_le_mul_of_nonneg_left hmc hσ.le
  have hle : M*κ ≤ σ := by nlinarith
  linarith

/-- Move the closure approximation into the L1 error without changing the
structured or uniform summands. The L1 size is expressed by a seminorm. -/
theorem v26_decomposition_closure_error {E : Type*} [AddCommGroup E]
    (L : E → ℝ) (hadd : ∀ x y, L (x+y) ≤ L x+L y)
    (f s u v : E) (τ : ℝ) (hv : L v ≤ τ/2)
    (he : L (f-(s+u+v)) ≤ τ/2) :
    ∃ v' : E, f = s+u+v' ∧ L v' ≤ τ := by
  refine ⟨v+(f-(s+u+v)), ?_, ?_⟩
  · abel
  · exact (hadd _ _).trans (by linarith)

end OpenAI086

end
