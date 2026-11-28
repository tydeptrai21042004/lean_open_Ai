import Mathlib

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.FinitePredictorOrthogonality
section

/-!
# Lemma 5.3: exact corrected predictor identity on an arbitrary finite cell

This develops the real finite-weighted analogue of the augmented-column
orthogonality relation in the manuscript. Unlike the old scalar example,
this result quantifies over the whole cell and keeps the private-component
AVERAGE of the actual input. It is a rigorous algebraic ingredient for a
future projection/conditional-expectation formalization of equation (7).

It is not an analytic proof of Lemma 5.3, and requires a kernel build before
being reported as Lean-verified.
-/

namespace OpenAI086

/-- If the augmented predictor `(ψ, √ε e_p)` is orthogonal to the
projection residual on a normalized weighted finite cell, the physical
predictor moment includes the private input average. -/
theorem finite_predictor_weighted_orthogonality
    {n : ℕ} (w f ψ privateInput : Fin n → ℝ)
    (ε a : ℝ) (hε : 0 ≤ ε)
    (hw : (∑ i : Fin n, w i) = 1)
    (hortho : (∑ i : Fin n,
      w i * (((f i - a * ψ i) * ψ i) +
        Real.sqrt ε * (privateInput i - Real.sqrt ε * a))) = 0) :
    (∑ i : Fin n, w i * ((f i - a * ψ i) * ψ i)) =
      ε * a - Real.sqrt ε * (∑ i : Fin n, w i * privateInput i) := by
  have hs : Real.sqrt ε * Real.sqrt ε = ε := by
    simpa [pow_two] using Real.sq_sqrt hε
  have expand :
      (∑ i : Fin n,
        w i * (((f i - a * ψ i) * ψ i) +
          Real.sqrt ε * (privateInput i - Real.sqrt ε * a))) =
        (∑ i : Fin n, w i * ((f i - a * ψ i) * ψ i)) +
          Real.sqrt ε * (∑ i : Fin n, w i * privateInput i) -
          (Real.sqrt ε * Real.sqrt ε * a) * (∑ i : Fin n, w i) := by
    calc
      _ = ∑ i : Fin n,
          (w i * ((f i - a * ψ i) * ψ i) +
            Real.sqrt ε * (w i * privateInput i) -
            (Real.sqrt ε * Real.sqrt ε * a) * w i) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum]
  rw [expand, hw, hs] at hortho
  linarith

/-- The shorter manuscript identity is valid if the weighted private
input mean is zero (e.g. for a purely physical input). -/
theorem finite_predictor_weighted_physical_input
    {n : ℕ} (w f ψ privateInput : Fin n → ℝ)
    (ε a : ℝ) (hε : 0 ≤ ε)
    (hw : (∑ i : Fin n, w i) = 1)
    (hp : (∑ i : Fin n, w i * privateInput i) = 0)
    (hortho : (∑ i : Fin n,
      w i * (((f i - a * ψ i) * ψ i) +
        Real.sqrt ε * (privateInput i - Real.sqrt ε * a))) = 0) :
    (∑ i : Fin n, w i * ((f i - a * ψ i) * ψ i)) = ε * a := by
  have h := finite_predictor_weighted_orthogonality
    w f ψ privateInput ε a hε hw hortho
  simpa [hp] using h

end OpenAI086

end

-- Original module: OpenAI086.PaperGreedyInsertion
section

/-! Lemmas 5.4 and 5.6 (pp.33–36): charge an inserted atom to
projection-energy increments, and aggregate simultaneous child refits.
The local detection theorem and actual nested dyadic construction are
separate obligations. -/
namespace OpenAI086

/-- A residual moment at least ρ against a vector of norm ≤ K,
when the new residual annihilates that vector, forces a projection jump. -/
theorem v26_fresh_moment_jump {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x old new φ : X) (ρ K : ℝ)
    (hρ : 0 ≤ ρ) (hK : 0 < K)
    (hm : ρ ≤ |inner ℝ (x-old) φ|) (hn : inner ℝ (x-new) φ = 0)
    (hφ : ‖φ‖ ≤ K) : ρ/K ≤ ‖new-old‖ := by
  have he : inner ℝ (x-old) φ = inner ℝ (new-old) φ := by
    rw [inner_sub_left] at hn ⊢
    linarith
  rw [he] at hm
  have hc : |inner ℝ (new-old) φ| ≤ ‖new-old‖*‖φ‖ := by
    rw [abs_le]
    constructor
    · have hh := real_inner_le_norm (-(new-old)) φ
      rw [inner_neg_left, norm_neg] at hh
      linarith
    · exact real_inner_le_norm _ _
  apply (div_le_iff₀ hK).2
  calc
    ρ ≤ |inner ℝ (new-old) φ| := hm
    _ ≤ ‖new-old‖*‖φ‖ := hc
    _ ≤ ‖new-old‖*K := mul_le_mul_of_nonneg_left hφ (norm_nonneg _)
    _ = K*‖new-old‖ := mul_comm _ _

/-- Total charge of all successful insertions is bounded by telescoping
energy, with no factor for the number of projection depths. -/
theorem v26_insertion_energy_charge (N : ℕ) (E w : ℕ → ℝ) (c : ℝ)
    (h : ∀ n < N, c*w n ≤ E (n+1)-E n) :
    c*(∑ n ∈ Finset.range N, w n) ≤ E N-E 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ha := ih (fun j hj => h j (by omega))
    have hb := h n (by omega)
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- A coarse moment lower bound controls childwise energy by weighted
Cauchy–Schwarz; weights are child lengths, and need not be uniform. -/
theorem v26_child_moment_energy {I : Type*} (s : Finset I)
    (w a : I → ℝ) (W ρ : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : ∑ i ∈ s, w i = W) (hWpos : 0 < W) (hρ : 0 ≤ ρ)
    (hm : W*ρ ≤ ∑ i ∈ s, w i*a i) :
    W*ρ^2 ≤ ∑ i ∈ s, w i*a i^2 := by
  have hh : 0 ≤ ∑ i ∈ s, w i*(a i-ρ)^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have he : (∑ i ∈ s, w i*(a i-ρ)^2) =
      (∑ i ∈ s, w i*a i^2)-2*ρ*(∑ i ∈ s, w i*a i)+ρ^2*W := by
    rw [← hW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he] at hh
  have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*ρ)
  nlinarith

end OpenAI086

end

-- Original module: OpenAI086.PaperV51StaggeredExpansion
section

/-!
V51 exact algebraic expansion used by the staggered-accuracy arguments
in Section 5.  This is the product identity only; the paper's estimates
for the increment factors, predictor moments, and delayed projections
remain separate analytic obligations.
-/
namespace OpenAI086

/-- Four-slot telescoping with the earlier factors taken at the new
accuracy and the later factors at the old accuracy. -/
theorem v51_four_slot_product_telescoping
    {R : Type*} [CommRing R]
    (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    a0*a1*a2*a3 - b0*b1*b2*b3 =
      (a0-b0)*a1*a2*a3 +
      b0*(a1-b1)*a2*a3 +
      b0*b1*(a2-b2)*a3 +
      b0*b1*b2*(a3-b3) := by
  ring

/-- A four-slot product difference is controlled by the four one-slot
increments; no hidden count of the intermediate accuracy levels occurs. -/
theorem v51_four_slot_product_difference_bound
    (a0 a1 a2 a3 b0 b1 b2 b3 : ℂ) :
    ‖a0*a1*a2*a3-b0*b1*b2*b3‖ ≤
      ‖a0-b0‖*‖a1‖*‖a2‖*‖a3‖ +
      ‖b0‖*‖a1-b1‖*‖a2‖*‖a3‖ +
      ‖b0‖*‖b1‖*‖a2-b2‖*‖a3‖ +
      ‖b0‖*‖b1‖*‖b2‖*‖a3-b3‖ := by
  rw [v51_four_slot_product_telescoping]
  calc
    _ ≤ ‖(a0-b0)*a1*a2*a3‖ +
        ‖b0*(a1-b1)*a2*a3‖ +
        ‖b0*b1*(a2-b2)*a3‖ +
        ‖b0*b1*b2*(a3-b3)‖ := by
      calc
        _ = ‖((a0-b0)*a1*a2*a3 + b0*(a1-b1)*a2*a3) +
            (b0*b1*(a2-b2)*a3 + b0*b1*b2*(a3-b3))‖ := by congr 1 <;> ring
        _ ≤ ‖(a0-b0)*a1*a2*a3 + b0*(a1-b1)*a2*a3‖ +
            ‖b0*b1*(a2-b2)*a3 + b0*b1*b2*(a3-b3)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ = _ := by simp [norm_mul, mul_assoc, add_assoc]

end OpenAI086

end
