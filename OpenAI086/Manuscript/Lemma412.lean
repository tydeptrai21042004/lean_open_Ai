import OpenAI086.Manuscript.Theorem47
import OpenAI086.Section04_QuadraticCharts.InverseTransfer
import OpenAI086.PaperProofs.PaperDetectionExtraction

/-!
# Lemma 4.12 (pp. 27–29): the chain of tolerances, and quasipolynomial budgets

* `Quasi.qp C x = exp(C (1+x)^C)` — the paper's class of bounds, with `x = log(1/δ)`; closed under
  products (`qp_mul`) and composition (`qp_comp`). `quasiBound C δ` of `Theorem47.lean` is
  `qp C (log (1/δ))`.
* `replace_first`, `replace_second` — the two bounded-input decompositions.
* `chain` — the whole deduction after clipping, for the bilinear form `B(h, u) = H_I(R, h, u, v_B)`:
  a form of size `≥ 3δ/4` forces a first moment of size `> δ₁/(2D₁) = δ/(16 A₁A₂D₀D₁)`, with
  the text's `δ₀ = δ/(4A₁A₂)`, `δ₁ = δ₀/(2D₀)`.
* `final_budget` — the inverse of the final size is quasipolynomial.

The inputs of `chain` are hypotheses, each naming the result that supplies it: Lemma 4.10 (the two
decompositions), Lemma 4.11 (the error forms), Lemma 4.5 (`sep`), Lemma 4.6 (`split`).
The extraction steps use the older `v26_weighted_witness`, `v26_weighted_pair_witness` and
`v215_separated_detection`.
-/

namespace OpenAI086.Manuscript

/-! ### Quasipolynomial budgets -/

namespace Quasi

noncomputable section

/-- `exp(C (1+x)^C)`. -/
def qp (C : ℕ) (x : ℝ) : ℝ := Real.exp (C * (1 + x) ^ C)

theorem quasiBound_eq (C : ℕ) (δ : ℝ) : quasiBound C δ = qp C (Real.log (1 / δ)) := rfl

theorem qp_pos (C : ℕ) (x : ℝ) : 0 < qp C x := Real.exp_pos _

theorem exponent_mono {A B m n : ℕ} (hAB : A ≤ B) (hmn : m ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (A : ℝ) * (1 + x) ^ m ≤ B * (1 + x) ^ n := by
  have h1 : (1 : ℝ) ≤ 1 + x := by linarith
  exact mul_le_mul (by exact_mod_cast hAB) (pow_le_pow_right₀ h1 hmn)
    (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)

theorem qp_mono {C C' : ℕ} (h : C ≤ C') {x : ℝ} (hx : 0 ≤ x) : qp C x ≤ qp C' x :=
  Real.exp_le_exp.2 (exponent_mono h h hx)

theorem one_le_qp (C : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ qp C x :=
  Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))

/-- **Closed under products.** -/
theorem qp_mul (C C' : ℕ) {x : ℝ} (hx : 0 ≤ x) : qp C x * qp C' x ≤ qp (C + C') x := by
  unfold qp
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := exponent_mono (A := C) (B := C) le_rfl (Nat.le_add_right C C') hx
  have h2 := exponent_mono (A := C') (B := C') le_rfl (Nat.le_add_left C' C) hx
  have e : ((C + C' : ℕ) : ℝ) * (1 + x) ^ (C + C') =
      C * (1 + x) ^ (C + C') + C' * (1 + x) ^ (C + C') := by
    rw [Nat.cast_add, add_mul]
  rw [e]
  exact add_le_add h1 h2

theorem mul_le_qp {a b x : ℝ} {C C' : ℕ} (hx : 0 ≤ x) (ha : a ≤ qp C x) (hb0 : 0 ≤ b)
    (hb : b ≤ qp C' x) : a * b ≤ qp (C + C') x :=
  (mul_le_mul ha hb hb0 (qp_pos C x).le).trans (qp_mul C C' hx)

/-- **Closed under composition**: if `1 + y ≤ a (1+x)^m` then `qp C y` is a `qp` in `x`. -/
theorem qp_comp (C a m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hyx : 1 + y ≤ a * (1 + x) ^ m) : qp C y ≤ qp (C * a ^ C + m * C) x := by
  refine Real.exp_le_exp.2 ?_
  have h1 : (1 + y) ^ C ≤ (a * (1 + x) ^ m) ^ C := pow_le_pow_left₀ (by linarith) hyx C
  calc (C : ℝ) * (1 + y) ^ C ≤ C * (a * (1 + x) ^ m) ^ C :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((C * a ^ C : ℕ) : ℝ) * (1 + x) ^ (m * C) := by
        rw [mul_pow, ← pow_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc]
    _ ≤ ((C * a ^ C + m * C : ℕ) : ℝ) * (1 + x) ^ (C * a ^ C + m * C) :=
        exponent_mono (Nat.le_add_right _ _) (Nat.le_add_left _ _) hx

/-- **A tolerance with quasipolynomial inverse can be fed into another quasipolynomial bound.** -/
theorem quasiBound_comp (C C' : ℕ) {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (h : 1 / τ ≤ qp C x) : quasiBound C' τ ≤ qp (C' * (C + 1) ^ C' + C * C') x := by
  have h1 : 1 ≤ 1 / τ := (one_le_div hτ).2 hτ1
  have hy : 0 ≤ Real.log (1 / τ) := Real.log_nonneg h1
  have hlog : Real.log (1 / τ) ≤ C * (1 + x) ^ C := by
    have := Real.log_le_log (by linarith) h
    unfold qp at this
    rwa [Real.log_exp] at this
  have hp : (1 : ℝ) ≤ (1 + x) ^ C := one_le_pow₀ (by linarith)
  rw [quasiBound_eq]
  refine qp_comp C' (C + 1) C hx hy ?_
  push_cast
  linarith

theorem sixteen_le_qp {x : ℝ} (hx : 0 ≤ x) : 16 ≤ qp 3 x := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h4 : Real.exp 3 ≤ qp 3 x := by
    refine Real.exp_le_exp.2 ?_
    have hp : (1 : ℝ) ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith)
    push_cast
    linarith
  rw [h3] at h2
  norm_num at h2
  linarith

/-- **The final budget of Lemma 4.12**: `16 A₁ A₂ D₀ D₁ / δ` is quasipolynomial. -/
theorem final_budget {δ x A₁ A₂ D₀ D₁ : ℝ} {c₁ c₂ c₃ c₄ : ℕ} (hx : 0 ≤ x) (hδ : 0 < δ)
    (hδx : Real.log (1 / δ) ≤ x) (h₁ : A₁ ≤ qp c₁ x) (h₂ : A₂ ≤ qp c₂ x) (h₃ : D₀ ≤ qp c₃ x)
    (h₄ : D₁ ≤ qp c₄ x) (p₂ : 0 ≤ A₂) (p₃ : 0 ≤ D₀) (p₄ : 0 ≤ D₁) (p₁ : 0 ≤ A₁) :
    16 * A₁ * A₂ * D₀ * D₁ * (1 / δ) ≤ qp (3 + c₁ + c₂ + c₃ + c₄ + 1) x := by
  have hd : 1 / δ ≤ qp 1 x := by
    have h0 : 0 < 1 / δ := one_div_pos.2 hδ
    calc 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log h0).symm
      _ ≤ qp 1 x := by
        refine Real.exp_le_exp.2 ?_
        rw [Nat.cast_one, one_mul, pow_one]
        linarith
  exact mul_le_qp hx (mul_le_qp hx (mul_le_qp hx (mul_le_qp hx (mul_le_qp hx
    (sixteen_le_qp hx) p₁ h₁) p₂ h₂) p₃ h₃) p₄ h₄) (one_div_pos.2 hδ).le hd

end

end Quasi

/-! ### The chain -/

namespace Detection

open Finset

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- First decomposition: replacing `h` by its structured part costs `δ/50`. -/
theorem replace_first (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {h s e₁ e₂ : E} {u : F} {δ : ℝ} (hδ : 0 < δ)
    (hh : h = s + e₁ + e₂) (hlow : 3 * δ / 4 ≤ ‖B h u‖) (he₁ : ‖B e₁ u‖ ≤ δ / 100)
    (he₂ : ‖B e₂ u‖ ≤ δ / 100) : δ / 2 < ‖B s u‖ := by
  have e : B h u = B s u + B e₁ u + B e₂ u := by
    rw [hh, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
  have h1 : ‖B h u‖ ≤ ‖B s u‖ + ‖B e₁ u‖ + ‖B e₂ u‖ := by
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

theorem apply_sum_left (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {ι : Type*} (S : Finset ι) (a : ι → ℂ) (φ : ι → E)
    (u : F) : B (∑ i ∈ S, a i • φ i) u = ∑ i ∈ S, a i * B (φ i) u := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem apply_sum_right (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {κ : Type*} (T : Finset κ) (b : κ → ℂ) (ψ : κ → F)
    (x : E) : B x (∑ k ∈ T, b k • ψ k) = ∑ k ∈ T, b k * B x (ψ k) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Second decomposition: "Sum the error estimates separately over the atoms of `s₁`." -/
theorem replace_second (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (φ : ι → E) {u t g₁ g₂ : F} {δ A₁ : ℝ} (hδ : 0 < δ) (hA₁ : 0 < A₁)
    (ha : ∑ i ∈ S, ‖a i‖ ≤ A₁) (hu : u = t + g₁ + g₂)
    (hlow : δ / 2 < ‖B (∑ i ∈ S, a i • φ i) u‖)
    (hg₁ : ∀ i ∈ S, ‖B (φ i) g₁‖ ≤ δ / (100 * A₁))
    (hg₂ : ∀ i ∈ S, ‖B (φ i) g₂‖ ≤ δ / (100 * A₁)) :
    δ / 4 < ‖B (∑ i ∈ S, a i • φ i) t‖ := by
  have err : ∀ g : F, (∀ i ∈ S, ‖B (φ i) g‖ ≤ δ / (100 * A₁)) →
      ‖B (∑ i ∈ S, a i • φ i) g‖ ≤ δ / 100 := by
    intro g hg
    rw [apply_sum_left]
    have hτ : 0 ≤ δ / (100 * A₁) := by positivity
    calc ‖∑ i ∈ S, a i * B (φ i) g‖ ≤ ∑ i ∈ S, ‖a i * B (φ i) g‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, ‖a i‖ * (δ / (100 * A₁)) := Finset.sum_le_sum fun i hi => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hg i hi) (norm_nonneg _)
      _ = (∑ i ∈ S, ‖a i‖) * (δ / (100 * A₁)) := (Finset.sum_mul _ _ _).symm
      _ ≤ A₁ * (δ / (100 * A₁)) := mul_le_mul_of_nonneg_right ha hτ
      _ = δ / 100 := by
          have := hA₁.ne'
          first
          | (field_simp; done)
          | (field_simp; ring)
  have e1 := err g₁ hg₁
  have e2 := err g₂ hg₂
  set s := ∑ i ∈ S, a i • φ i with hs
  have e : B s u = B s t + B s g₁ + B s g₂ := by rw [hu, map_add, map_add]
  have h1 : ‖B s u‖ ≤ ‖B s t‖ + ‖B s g₁‖ + ‖B s g₂‖ := by
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- A sum approximating `X` within `τ` is at least `‖X‖ - τ`. -/
theorem lower_of_approx {X Y : ℂ} {τ : ℝ} (h : ‖X - Y‖ ≤ τ) : ‖X‖ - τ ≤ ‖Y‖ := by
  have h1 : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
    have := norm_add_le (X - Y) Y
    rwa [sub_add_cancel] at this
  linarith

/-- **Lemma 4.12 after clipping.**  `B h u = H_I(R, h, u, v_B)`.

* `hh, hu` with `ha, hb`: Lemma 4.10 for the two clipped inputs; `he`, `hg`: Lemma 4.11.
* `sep`: Lemma 4.5 with the shells above `T₀` discarded — the form at an atom pair is a finite
  sum `∑ c_m T_m` up to `δ₀/4`, `∑|c_m| ≤ D₀`.
* `split`: Lemma 4.6 — a term with `|T_m| > δ₁` is `∑ c'_ν p_ν q_ν` up to `δ₁/10`, where
  `∑|c'_ν| ≤ D₁`, `|q_ν| ≤ 1` and `p_ν` is a moment of `R` against an allowed atom (`Mom`).

Conclusion: some moment of `R` exceeds `δ₁/(2D₁)`. -/
theorem chain (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (Mom : ℂ → Prop) {ι κ μ ν : Type*}
    (S : Finset ι) (T : Finset κ) (a : ι → ℂ) (b : κ → ℂ) (φ : ι → E) (ψ : κ → F)
    {h e₁ e₂ : E} {u g₁ g₂ : F} {δ A₁ A₂ D₀ D₁ δ₀ δ₁ : ℝ} (hδ : 0 < δ) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hδ₀ : δ₀ = δ / (4 * A₁ * A₂))
    (hδ₁ : δ₁ = δ₀ / (2 * D₀))
    (ha : ∑ i ∈ S, ‖a i‖ ≤ A₁) (hb : ∑ k ∈ T, ‖b k‖ ≤ A₂)
    (hh : h = (∑ i ∈ S, a i • φ i) + e₁ + e₂) (hu : u = (∑ k ∈ T, b k • ψ k) + g₁ + g₂)
    (hlow : 3 * δ / 4 ≤ ‖B h u‖) (he₁ : ‖B e₁ u‖ ≤ δ / 100) (he₂ : ‖B e₂ u‖ ≤ δ / 100)
    (hg₁ : ∀ i ∈ S, ‖B (φ i) g₁‖ ≤ δ / (100 * A₁))
    (hg₂ : ∀ i ∈ S, ‖B (φ i) g₂‖ ≤ δ / (100 * A₁))
    (Tm : ι → κ → μ → ℂ)
    (sep : ∀ i ∈ S, ∀ k ∈ T, ∃ (M : Finset μ) (c : μ → ℂ), ∑ m ∈ M, ‖c m‖ ≤ D₀ ∧
      ‖B (φ i) (ψ k) - ∑ m ∈ M, c m * Tm i k m‖ ≤ δ₀ / 4)
    (split : ∀ i k m, δ₁ < ‖Tm i k m‖ → ∃ (N : Finset ν) (c p q : ν → ℂ),
      ∑ n ∈ N, ‖c n‖ ≤ D₁ ∧ (∀ n ∈ N, ‖q n‖ ≤ 1) ∧ (∀ n ∈ N, Mom (p n)) ∧
      ‖Tm i k m - ∑ n ∈ N, c n * (p n * q n)‖ ≤ δ₁ / 10) :
    ∃ p, Mom p ∧ δ₁ / (2 * D₁) < ‖p‖ := by
  have hδ₀p : 0 < δ₀ := by rw [hδ₀]; positivity
  have hδ₁p : 0 < δ₁ := by rw [hδ₁]; positivity
  have s1 := replace_first B hδ hh hlow he₁ he₂
  have s2 := replace_second B S a φ hδ hA₁ ha hu s1 hg₁ hg₂
  -- an atom pair with a large form
  have e : B (∑ i ∈ S, a i • φ i) (∑ k ∈ T, b k • ψ k) =
      ∑ i ∈ S, a i * ∑ k ∈ T, b k * B (φ i) (ψ k) := by
    rw [apply_sum_left]
    exact Finset.sum_congr rfl fun i _ => by rw [apply_sum_right]
  have hAA : A₁ * (A₂ * δ₀) = δ / 4 := by
    have h1 := hA₁.ne'
    have h2 := hA₂.ne'
    rw [hδ₀]
    first
    | (field_simp; done)
    | (field_simp; ring)
  rw [e, ← hAA] at s2
  obtain ⟨i, hi, k, hk, hik⟩ := v26_weighted_pair_witness S T a b (fun i k => B (φ i) (ψ k))
    A₁ A₂ δ₀ hA₁.le hA₂.le hδ₀p.le ha hb s2
  -- a separated term
  obtain ⟨M, c, hc, hM⟩ := sep i hi k hk
  have hDδ : D₀ * δ₁ = δ₀ / 2 := by
    have h1 := hD₀.ne'
    rw [hδ₁]
    first
    | (field_simp; done)
    | (field_simp; ring)
  have s3 : D₀ * δ₁ < ‖∑ m ∈ M, c m * Tm i k m‖ := by
    have := lower_of_approx hM
    rw [hDδ]
    linarith
  obtain ⟨m, -, hm⟩ := v26_weighted_witness M c (Tm i k) D₀ δ₁ hδ₁p.le hc s3
  -- a moment of `R`
  obtain ⟨N, c', p, q, hc', hq, hp, hN⟩ := split i k m hm
  have hDδ' : D₁ * (δ₁ / (2 * D₁)) = δ₁ / 2 := by
    have h1 := hD₁.ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  have s4 : D₁ * (δ₁ / (2 * D₁)) < ‖∑ n ∈ N, c' n * (p n * q n)‖ := by
    have := lower_of_approx hN
    rw [hDδ']
    linarith
  obtain ⟨n, hn, hfin⟩ := v215_separated_detection N c' p q D₁ (δ₁ / (2 * D₁)) (by positivity)
    hc' hq s4
  exact ⟨p n, hp n hn, hfin⟩

/-- The size found by `chain`, in terms of the budgets. -/
theorem chain_size {δ A₁ A₂ D₀ D₁ : ℝ} (hδ : 0 < δ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hD₀ : 0 < D₀)
    (hD₁ : 0 < D₁) :
    (δ / (4 * A₁ * A₂) / (2 * D₀) / (2 * D₁))⁻¹ = 16 * A₁ * A₂ * D₀ * D₁ * (1 / δ) := by
  have h0 := hδ.ne'
  have h1 := hA₁.ne'
  have h2 := hA₂.ne'
  have h3 := hD₀.ne'
  have h4 := hD₁.ne'
  first
  | (field_simp; done)
  | (field_simp; ring)

end Detection

end OpenAI086.Manuscript

#print axioms OpenAI086.Manuscript.Detection.chain
#print axioms OpenAI086.Manuscript.Quasi.quasiBound_comp
