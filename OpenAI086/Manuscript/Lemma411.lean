import OpenAI086.Manuscript.Lemma48Triangle

/-!
# Lemma 4.11 of the manuscript (p. 27), first bound: the generalized von Neumann estimate

The paper reduces the first bound of Lemma 4.11 (by the Fourier expansion of the kernel) to
the progression averages on the fixed circle, and proves for them

  `|∫∫ R(y_j) g(y_i) b(y_k) c(y_ℓ) dμ(x) dμ(t)| ≤ ‖R‖₂ ‖g‖_U ‖b‖_∞ ‖c‖_∞`,  `y_s = x + s t`,

by three Cauchy–Schwarz steps followed by rescaling the cube parameters.  This file proves that
estimate on any abelian group `G` with a translation-invariant probability measure `μ` on which
multiplication by a nonzero integer preserves `μ` (true on `T₁₆`:
`Measure.measurePreserving_zsmul`), with the paper's argument:

1. `Φ = ∫ R · D₁`, `D₁(x) = ∫ g(x+αt) b(x+βt) c(x+γt) dt`; Cauchy–Schwarz in `x`, and
   `∫ |D₁|² = ∫_h Ψ₁(h)` (`integral_mul_conj_inner`).
2. In `Ψ₁(h)` move the `c`-factor to the base point (`integral_shift`), Cauchy–Schwarz again:
   `|Ψ₁(h)| ≤ ‖Δ_h c‖₂ ‖D₂(h)‖₂ ≤ ‖D₂(h)‖₂`.
3. `∫ |D₂(h)|² = ∫_{h'} Ψ₂(h,h')`, and `Ψ₂(h,h') = (∫ Δ b)(∫ Δ²g)` (`integral_factor`).
4. Two more Cauchy–Schwarz (Jensen) steps and `∫_{h,h'} |∫ Δ_{h,h'} g|² = ‖g‖_U⁸`
   (`gowers8_eq_Z`), after rescaling `h ↦ α h`, `h' ↦ (α-γ) h'`.

Main results:
* `vonNeumann_one` — for `|g|, |b|, |c| ≤ 1`: `|Φ| ≤ ‖R‖₂ ‖g‖_U`.
* `vonNeumann` — for `|g| ≤ M_g`, `|b| ≤ M_b`, `|c| ≤ M_c` (`M > 0`):
  `|Φ| ≤ ‖R‖₂ ‖g‖_U M_b M_c`.
* `vonNeumann_circle` — the statement on `T₁₆`.

`α, β, γ` are the slot differences `i - j, k - j, ℓ - j`; the hypotheses used are
`α ≠ 0`, `α ≠ γ`, `α ≠ β` (all true for four distinct slots).
-/

namespace OpenAI086.Manuscript.VonNeumann

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

/-! ### Generic helpers -/

theorem nle1 {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ ha (norm_nonneg _) hb

theorem cle1 {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖conj a‖ ≤ 1 := by
  rw [Complex.norm_conj]
  exact ha

theorem en1 {z : ℂ} (h : ‖z‖ ≤ 1) : ‖z‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 h

theorem int1 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (ν : Measure X)
    [IsFiniteMeasure ν] {F : X → E} (hF : Measurable F) (h1 : ∀ x, ‖F x‖ ≤ 1) :
    Integrable F ν :=
  Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ h1)

theorem nint1 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure X) [IsProbabilityMeasure ν] {F : X → E} (h1 : ∀ x, ‖F x‖ ≤ 1) :
    ‖∫ x, F x ∂ν‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ h1)
  rwa [probReal_univ, mul_one] at h

theorem meas_param {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y)
    [SFinite ν] {F : X → Y → ℂ} (hF : Measurable fun p : X × Y => F p.1 p.2) :
    Measurable fun x => ∫ y, F x y ∂ν :=
  (StronglyMeasurable.integral_prod_right' (ν := ν) (f := fun p : X × Y => F p.1 p.2)
    hF.stronglyMeasurable).measurable

theorem meas_param_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y)
    [SFinite ν] {F : X → Y → ℝ} (hF : Measurable fun p : X × Y => F p.1 p.2) :
    Measurable fun x => ∫ y, F x y ∂ν :=
  (StronglyMeasurable.integral_prod_right' (ν := ν) (f := fun p : X × Y => F p.1 p.2)
    hF.stronglyMeasurable).measurable

/-- Cauchy–Schwarz for a Bochner integral of a product. -/
theorem enorm_integral_mul_le {X : Type*} [MeasurableSpace X] (ν : Measure X) {F K : X → ℂ}
    (hF : Measurable F) (hK : Measurable K) :
    ‖∫ x, F x * K x ∂ν‖ₑ ≤
      (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖K x‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
  calc ‖∫ x, F x * K x ∂ν‖ₑ ≤ ∫⁻ x, ‖F x * K x‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x, ((fun x => ‖F x‖ₑ) * fun x => ‖K x‖ₑ) x ∂ν :=
        lintegral_congr fun x => enorm_mul _ _
    _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
        hF.enorm.aemeasurable hK.enorm.aemeasurable

/-- Jensen: `∫ f ≤ (∫ f²)^{1/2}` on a probability space. -/
theorem jensen2 {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f ν) :
    ∫⁻ x, f x ∂ν ≤ (∫⁻ x, f x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf
    (aemeasurable_const : AEMeasurable (fun _ : X => (1 : ℝ≥0∞)) ν)
  have e1 : ∫⁻ _x, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂ν = 1 := by
    simp only [ENNReal.one_rpow, lintegral_const, measure_univ, one_mul]
  rw [e1, ENNReal.one_rpow, mul_one] at h
  calc ∫⁻ x, f x ∂ν = ∫⁻ x, (f * fun _ => (1 : ℝ≥0∞)) x ∂ν :=
        lintegral_congr fun x => (mul_one _).symm
    _ ≤ _ := h

/-- `∫ f^{1/2} ≤ (∫ f)^{1/2}` on a probability space. -/
theorem sqrt_jensen {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ^ (1 / 2 : ℝ) ∂ν ≤ (∫⁻ x, f x ∂ν) ^ (1 / 2 : ℝ) := by
  have h := jensen2 ν (f := fun x => f x ^ (1 / 2 : ℝ)) (hf.pow_const _).aemeasurable
  have e : ∀ x, (f x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = f x := fun x => by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [e] at h
  exact h

theorem lint_sq_le_one {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℂ} (h1 : ∀ x, ‖F x‖ ≤ 1) : ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂ν ≤ 1 :=
  calc ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂ν ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν :=
        lintegral_mono fun x => ENNReal.rpow_le_one (en1 (h1 x)) (by norm_num)
    _ = 1 := by rw [lintegral_const, measure_univ, one_mul]

/-- Moving the middle factor of a triple product to the front preserves the measure. -/
theorem tau_mp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μa : Measure A) (μb : Measure B) (μc : Measure C) [SFinite μa] [SFinite μb] [SFinite μc] :
    MeasurePreserving (fun p : A × B × C => (p.2.1, p.1, p.2.2)) (μa.prod (μb.prod μc))
      (μb.prod (μa.prod μc)) := by
  have h := (measurePreserving_prodAssoc μb μa μc).comp
    (((Measure.measurePreserving_swap (μ := μa) (ν := μb)).prod (MeasurePreserving.id μc)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc μa μb μc)))
  exact h

/-! ### The setting -/

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G] [MeasurableConstSMul ℤ G]

/-- The multiplicative difference `Δ_{n h} f (y) = f(y) · conj f(y + n h)`. -/
def mdiff (n : ℤ) (f : G → ℂ) (h y : G) : ℂ := f y * conj (f (y + n • h))

theorem mdiff_le (n : ℤ) {f : G → ℂ} (hf : ∀ y, ‖f y‖ ≤ 1) (h y : G) : ‖mdiff n f h y‖ ≤ 1 :=
  nle1 (hf y) (cle1 (hf _))

/-- The three-factor progression integrand. -/
def V3 (g b c : G → ℂ) (α β γ : ℤ) (x t : G) : ℂ :=
  g (x + α • t) * b (x + β • t) * c (x + γ • t)

/-- The two-factor progression integrand. -/
def V2 (u v : G → ℂ) (p q : ℤ) (x t : G) : ℂ := u (x + p • t) * v (x + q • t)

/-- The doubly differenced `g`. -/
def G2 (g : G → ℂ) (α α' : ℤ) (h h' y : G) : ℂ := mdiff α' (mdiff α g h) h' y

/-- The progression average `Φ = ∫∫ R(x) g(x+αt) b(x+βt) c(x+γt)`. -/
def Phi (μ : Measure G) (α β γ : ℤ) (R g b c : G → ℂ) : ℂ :=
  ∫ x, ∫ t, R x * (g (x + α • t) * b (x + β • t) * c (x + γ • t)) ∂μ ∂μ

/-! ### Pointwise identities -/

theorem pt3 (g b c : G → ℂ) (α β γ : ℤ) (x t h : G) :
    V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) =
      mdiff γ c h (x + γ • t) *
        (mdiff α g h (x + γ • t + (α - γ) • t) * mdiff β b h (x + γ • t + (β - γ) • t)) := by
  have a1 : x + γ • t + (α - γ) • t = x + α • t := by rw [sub_smul]; abel
  have a2 : x + γ • t + (β - γ) • t = x + β • t := by rw [sub_smul]; abel
  rw [a1, a2]
  simp only [V3, mdiff, map_mul, smul_add, ← add_assoc]
  ring

theorem pt2 (u v : G → ℂ) (p q : ℤ) (x t h : G) :
    V2 u v p q x t * conj (V2 u v p q x (t + h)) =
      mdiff q v h (x + q • t) * mdiff p u h (x + q • t + (p - q) • t) := by
  have a1 : x + q • t + (p - q) • t = x + p • t := by rw [sub_smul]; abel
  rw [a1]
  simp only [V2, mdiff, map_mul, smul_add, ← add_assoc]
  ring

theorem pt_cube (g : G → ℂ) (α α' : ℤ) (y h h' h'' : G) :
    Cube.cubeTerm (fun _ _ _ => g) (y, α • h, α' • h', h'') =
      G2 g α α' h h' y * conj (G2 g α α' h h' (y + h'')) := by
  show Cube.FA (fun _ _ _ => g) y (α • h) (α' • h') h'' *
      Cube.FB (fun _ _ _ => g) y (α • h) (α' • h') h'' = _
  simp only [Cube.FA, Cube.FB, G2, mdiff, map_mul, Complex.conj_conj]
  have e4 : y + h'' + α' • h' + α • h = y + α • h + α' • h' + h'' := by abel
  have e1 : y + α' • h' + α • h = y + α • h + α' • h' := add_right_comm _ _ _
  have e2 : y + h'' + α • h = y + α • h + h'' := add_right_comm _ _ _
  have e3 : y + h'' + α' • h' = y + α' • h' + h'' := add_right_comm _ _ _
  rw [e4, e1, e2, e3]
  ring

/-! ### Integral identities on `(G, μ)` -/

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- `∫ |∫ V(x,t) dt|² dx = ∫_h ∫_x ∫_t V(x,t) conj V(x,t+h)`. -/
theorem integral_mul_conj_inner {V : G → G → ℂ} (hV : Measurable fun p : G × G => V p.1 p.2)
    (h1 : ∀ x t, ‖V x t‖ ≤ 1) :
    ∫ x, (∫ t, V x t ∂μ) * conj (∫ s, V x s ∂μ) ∂μ =
      ∫ h, ∫ x, ∫ t, V x t * conj (V x (t + h)) ∂μ ∂μ ∂μ := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hW : Measurable fun q : (G × G) × G => V q.1.1 q.2 * conj (V q.1.1 (q.2 + q.1.2)) :=
    (hV.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hc.comp (hV.comp (measurable_fst.fst.prodMk (measurable_snd.add measurable_fst.snd))))
  have hb : ∀ x t h, ‖V x t * conj (V x (t + h))‖ ≤ 1 := fun x t h =>
    nle1 (h1 _ _) (cle1 (h1 _ _))
  have ha : ∀ x, (∫ t, V x t ∂μ) * conj (∫ s, V x s ∂μ) =
      ∫ t, ∫ h, V x t * conj (V x (t + h)) ∂μ ∂μ := by
    intro x
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show V x t * conj (∫ s, V x s ∂μ) = ∫ h, V x t * conj (V x (t + h)) ∂μ
    rw [integral_const_mul, integral_conj, integral_add_left_eq_self (fun s => V x s) t]
  calc ∫ x, (∫ t, V x t ∂μ) * conj (∫ s, V x s ∂μ) ∂μ
      = ∫ x, ∫ t, ∫ h, V x t * conj (V x (t + h)) ∂μ ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ ha)
    _ = ∫ x, ∫ h, ∫ t, V x t * conj (V x (t + h)) ∂μ ∂μ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        exact integral_integral_swap (int1 _
          (hW.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
          fun p => hb _ _ _)
    _ = ∫ h, ∫ x, ∫ t, V x t * conj (V x (t + h)) ∂μ ∂μ ∂μ :=
        integral_integral_swap (int1 _
          (meas_param μ (F := fun (p : G × G) t => V p.1 t * conj (V p.1 (t + p.2))) hW)
          fun p => nint1 μ fun t => hb _ _ _)

/-- Translating the base point by `n t`: `∫∫ F(x + n t, t) = ∫∫ F(x, t)`. -/
theorem integral_shift {F : G → G → ℂ} (hF : Measurable fun p : G × G => F p.1 p.2)
    (h1 : ∀ x t, ‖F x t‖ ≤ 1) (n : ℤ) :
    ∫ x, ∫ t, F (x + n • t) t ∂μ ∂μ = ∫ x, ∫ t, F x t ∂μ ∂μ := by
  have hs : Measurable fun p : G × G => F (p.1 + n • p.2) p.2 :=
    hF.comp ((measurable_fst.add (measurable_snd.const_smul n)).prodMk measurable_snd)
  rw [integral_integral_swap (int1 _ hs fun p => h1 _ _),
    integral_integral_swap (int1 _ hF fun p => h1 _ _)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show ∫ x, F (x + n • t) t ∂μ = ∫ x, F x t ∂μ
  calc ∫ x, F (x + n • t) t ∂μ = ∫ x, (fun y => F y t) (n • t + x) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => by
          show F (x + n • t) t = F (n • t + x) t
          rw [add_comm])
    _ = ∫ y, F y t ∂μ := integral_add_left_eq_self (fun y => F y t) (n • t)

/-- `∫∫ F(x) H(x + n t) = ∫ F ∫ H` when `t ↦ n t` preserves `μ`. -/
theorem integral_factor (Fx : G → ℂ) {H : G → ℂ} (hH : Measurable H) {n : ℤ}
    (hn : MeasurePreserving (fun z : G => n • z) μ μ) :
    ∫ x, ∫ t, Fx x * H (x + n • t) ∂μ ∂μ = (∫ x, Fx x ∂μ) * ∫ y, H y ∂μ := by
  have inner : ∀ x, ∫ t, H (x + n • t) ∂μ = ∫ y, H y ∂μ := by
    intro x
    have hm := integral_map (μ := μ) hn.measurable.aemeasurable (f := fun s => H (x + s))
      (by rw [hn.map_eq]; exact (hH.comp (measurable_const_add x)).aestronglyMeasurable)
    rw [hn.map_eq] at hm
    rw [← hm]
    exact integral_add_left_eq_self H x
  calc ∫ x, ∫ t, Fx x * H (x + n • t) ∂μ ∂μ = ∫ x, Fx x * ∫ y, H y ∂μ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show ∫ t, Fx x * H (x + n • t) ∂μ = Fx x * ∫ y, H y ∂μ
        rw [integral_const_mul, inner x]
    _ = (∫ x, Fx x ∂μ) * ∫ y, H y ∂μ := integral_mul_const _ _

/-- `∫_s ∫_y K(y) conj K(y + s) = (∫ K) conj (∫ K)`. -/
theorem integral_mul_conj_shift {K : G → ℂ} (hK : Measurable K) (h1 : ∀ y, ‖K y‖ ≤ 1) :
    ∫ s, ∫ y, K y * conj (K (y + s)) ∂μ ∂μ = (∫ y, K y ∂μ) * conj (∫ y, K y ∂μ) := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hm : Measurable fun p : G × G => K p.2 * conj (K (p.2 + p.1)) :=
    (hK.comp measurable_snd).mul (hc.comp (hK.comp (measurable_snd.add measurable_fst)))
  rw [integral_integral_swap (int1 _ hm fun p => nle1 (h1 _) (cle1 (h1 _))),
    ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show ∫ s, K y * conj (K (y + s)) ∂μ = K y * conj (∫ y, K y ∂μ)
  rw [integral_const_mul, integral_conj, integral_add_left_eq_self K y]

/-! ### The cube identity -/

section cube

variable (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
include hsc

/-- **The last integral is `‖g‖_U⁸`**: rescaling `h ↦ α h`, `h' ↦ α' h'`. -/
theorem gowers8_eq_G2 (g : G → ℂ) (hg : Measurable g) (hg1 : ∀ y, ‖g y‖ ≤ 1) {α α' : ℤ}
    (hα : α ≠ 0) (hα' : α' ≠ 0) :
    Cube.gowers8 μ g =
      ∫ h, ∫ h', ((‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2 : ℝ) : ℂ) ∂μ ∂μ := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hψ : MeasurePreserving
      (fun v : G × G × G × G => (v.2.2.2, α • v.1, α' • v.2.1, v.2.2.1))
      (μ.prod (μ.prod (μ.prod μ))) (μ.prod (μ.prod (μ.prod μ))) := by
    have h1 := (MeasurePreserving.id μ).prod ((MeasurePreserving.id μ).prod
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)))
    have h2 := (MeasurePreserving.id μ).prod (tau_mp μ μ μ)
    have h3 := tau_mp μ μ (μ.prod μ)
    have h4 := (MeasurePreserving.id μ).prod ((hsc α hα).prod
      ((hsc α' hα').prod (MeasurePreserving.id μ)))
    exact h4.comp (h3.comp (h2.comp h1))
  have hT : Measurable (Cube.cubeTerm (fun _ _ _ => g)) :=
    Cube.cubeTerm_measurable _ fun _ _ _ => hg
  have hT1 : ∀ z, ‖Cube.cubeTerm (fun _ _ _ => g) z‖ ≤ 1 := fun z =>
    (Cube.cubeTerm_bound _ zero_le_one (fun _ _ _ x => hg1 x) z).trans (by norm_num)
  have hTψ : Measurable fun v : G × G × G × G =>
      Cube.cubeTerm (fun _ _ _ => g) (v.2.2.2, α • v.1, α' • v.2.1, v.2.2.1) :=
    hT.comp hψ.measurable
  have hGm : ∀ h h', Measurable fun y => G2 g α α' h h' y := fun h h' => by
    simp only [G2, mdiff]
    fun_prop
  have hG1 : ∀ h h' y, ‖G2 g α α' h h' y‖ ≤ 1 := fun h h' y =>
    mdiff_le _ (mdiff_le _ hg1 h) h' y
  calc Cube.gowers8 μ g
      = ∫ u, Cube.cubeTerm (fun _ _ _ => g) u ∂(μ.prod (μ.prod (μ.prod μ))) := rfl
    _ = ∫ v, Cube.cubeTerm (fun _ _ _ => g) (v.2.2.2, α • v.1, α' • v.2.1, v.2.2.1)
          ∂(μ.prod (μ.prod (μ.prod μ))) := by
        conv_lhs => rw [← hψ.map_eq]
        exact integral_map hψ.measurable.aemeasurable hT.aestronglyMeasurable
    _ = ∫ h, ∫ h', ∫ h'', ∫ y, Cube.cubeTerm (fun _ _ _ => g) (y, α • h, α' • h', h'')
          ∂μ ∂μ ∂μ ∂μ := by
        refine (integral_prod _ (int1 _ hTψ fun v => hT1 _)).trans
          (integral_congr_ae (ae_of_all _ fun h => ?_))
        refine (integral_prod _ (int1 _ (hTψ.comp (measurable_const.prodMk measurable_id))
          fun v => hT1 _)).trans (integral_congr_ae (ae_of_all _ fun h' => ?_))
        exact integral_prod _ (int1 _ (hTψ.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))) fun v => hT1 _)
    _ = ∫ h, ∫ h', ∫ h'', ∫ y, G2 g α α' h h' y * conj (G2 g α α' h h' (y + h''))
          ∂μ ∂μ ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ fun h => integral_congr_ae (ae_of_all _ fun h' =>
          integral_congr_ae (ae_of_all _ fun h'' => integral_congr_ae (ae_of_all _ fun y =>
            pt_cube g α α' y h h' h''))))
    _ = ∫ h, ∫ h', (∫ y, G2 g α α' h h' y ∂μ) * conj (∫ y, G2 g α α' h h' y ∂μ) ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ fun h => integral_congr_ae (ae_of_all _ fun h' =>
          integral_mul_conj_shift μ (hGm h h') (hG1 h h')))
    _ = ∫ h, ∫ h', ((‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2 : ℝ) : ℂ) ∂μ ∂μ :=
        integral_congr_ae (ae_of_all _ fun h => integral_congr_ae (ae_of_all _ fun h' => by
          show (∫ y, G2 g α α' h h' y ∂μ) * conj (∫ y, G2 g α α' h h' y ∂μ) =
            ((‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2 : ℝ) : ℂ)
          rw [Complex.mul_conj', Complex.ofReal_pow]))

/-- **`‖g‖_U⁸` as the iterated integral of `|∫ Δ_{h,h'} g|²`.** -/
theorem gowers8_eq_Z (g : G → ℂ) (hg : Measurable g) (hg1 : ∀ y, ‖g y‖ ≤ 1) {α α' : ℤ}
    (hα : α ≠ 0) (hα' : α' ≠ 0) :
    ‖Cube.gowers8 μ g‖ₑ =
      ∫⁻ h, ∫⁻ h', ‖∫ y, G2 g α α' h h' y ∂μ‖ₑ ^ (2 : ℝ) ∂μ ∂μ := by
  have hjoint : Measurable fun q : (G × G) × G => G2 g α α' q.1.1 q.1.2 q.2 := by
    have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
    simp only [G2, mdiff]
    fun_prop
  have hI : Measurable fun q : G × G => ∫ y, G2 g α α' q.1 q.2 y ∂μ :=
    meas_param μ (F := fun (q : G × G) y => G2 g α α' q.1 q.2 y) hjoint
  have hI1 : ∀ h h', ‖∫ y, G2 g α α' h h' y ∂μ‖ ≤ 1 := fun h h' =>
    nint1 μ fun y => mdiff_le _ (mdiff_le _ hg1 h) h' y
  have hr1 : ∀ h h', ‖(‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2 : ℝ)‖ ≤ 1 := fun h h' => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (hI1 h h')
  have hrm : Measurable fun q : G × G => ‖∫ y, G2 g α α' q.1 q.2 y ∂μ‖ ^ 2 :=
    hI.norm.pow_const 2
  have hInner : ∀ h, Integrable (fun h' => ‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2) μ := fun h =>
    int1 _ (hrm.comp (measurable_const.prodMk measurable_id)) fun h' => hr1 h h'
  have hOuter : Integrable (fun h => ∫ h', ‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2 ∂μ) μ :=
    int1 _ (meas_param_real μ (F := fun h h' => ‖∫ y, G2 g α α' h h' y ∂μ‖ ^ 2) hrm)
      fun h => nint1 μ fun h' => hr1 h h'
  rw [gowers8_eq_G2 μ hsc g hg hg1 hα hα']
  simp only [integral_complex_ofReal]
  rw [← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun h => integral_nonneg fun h' => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hOuter
      (ae_of_all _ fun h => integral_nonneg fun h' => sq_nonneg _)]
  refine lintegral_congr fun h => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hInner h) (ae_of_all _ fun h' => sq_nonneg _)]
  refine lintegral_congr fun h' => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two]

end cube

/-! ### The three Cauchy–Schwarz steps -/

section steps

variable (g b c : G → ℂ) (hg : Measurable g) (hb : Measurable b) (hc : Measurable c)
  (hg1 : ∀ y, ‖g y‖ ≤ 1) (hb1 : ∀ y, ‖b y‖ ≤ 1) (hc1 : ∀ y, ‖c y‖ ≤ 1) (α β γ : ℤ)

include hg hb hc hg1 hb1 hc1

/-- Step 1: `∫ |D₁|² ≤ ∫_h |Ψ₁(h)|`. -/
theorem step_one :
    ∫⁻ x, ‖∫ t, V3 g b c α β γ x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ ≤
      ∫⁻ h, ‖∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ‖ₑ ∂μ := by
  have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hV : Measurable fun p : G × G => V3 g b c α β γ p.1 p.2 := by
    simp only [V3]
    fun_prop
  have hV1 : ∀ x t, ‖V3 g b c α β γ x t‖ ≤ 1 := fun x t =>
    nle1 (nle1 (hg1 _) (hb1 _)) (hc1 _)
  have hD := meas_param μ hV
  calc ∫⁻ x, ‖∫ t, V3 g b c α β γ x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ
      = ‖∫ x, (∫ t, V3 g b c α β γ x t ∂μ) * conj (∫ t, V3 g b c α β γ x t ∂μ) ∂μ‖ₑ :=
        (Cube.enorm_integral_mul_conj μ hD 1 fun x => nint1 μ fun t => hV1 x t).symm
    _ = ‖∫ h, ∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ ∂μ‖ₑ := by
        rw [integral_mul_conj_inner μ hV hV1]
    _ ≤ _ := enorm_integral_le_lintegral_enorm _

/-- Step 2: `|Ψ₁(h)| ≤ ‖D₂(h)‖₂`. -/
theorem step_two (h : G) :
    ‖∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ‖ₑ ≤
      (∫⁻ x, ‖∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^
        (1 / 2 : ℝ) := by
  have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hF : Measurable fun p : G × G =>
      mdiff γ c h p.1 * V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) p.1 p.2 := by
    simp only [V2, mdiff]
    fun_prop
  have hF1 : ∀ x t, ‖mdiff γ c h x * V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t‖ ≤ 1 :=
    fun x t => nle1 (mdiff_le _ hc1 _ _) (nle1 (mdiff_le _ hg1 _ _) (mdiff_le _ hb1 _ _))
  have hW : Measurable fun p : G × G => V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) p.1 p.2 := by
    simp only [V2, mdiff]
    fun_prop
  have hD2 := meas_param μ hW
  have hCm : Measurable fun x => mdiff γ c h x := by
    simp only [mdiff]
    fun_prop
  have e : ∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ =
      ∫ x, mdiff γ c h x * ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ ∂μ := by
    calc ∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ
        = ∫ x, ∫ t, mdiff γ c h (x + γ • t) *
            V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) (x + γ • t) t ∂μ ∂μ :=
          integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t =>
            pt3 g b c α β γ x t h))
      _ = ∫ x, ∫ t, mdiff γ c h x *
            V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ ∂μ :=
          integral_shift μ (F := fun x t => mdiff γ c h x *
            V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t) hF hF1 γ
      _ = _ := integral_congr_ae (ae_of_all _ fun x => integral_const_mul _ _)
  rw [e]
  calc ‖∫ x, mdiff γ c h x * ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ ∂μ‖ₑ
      ≤ (∫⁻ x, ‖mdiff γ c h x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^
            (1 / 2 : ℝ) := enorm_integral_mul_le μ hCm hD2
    _ ≤ 1 * (∫⁻ x, ‖∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ‖ₑ ^ (2 : ℝ)
          ∂μ) ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_one (lint_sq_le_one μ (mdiff_le _ hc1 h))
          (by norm_num)) le_rfl
    _ = _ := one_mul _

/-- Step 3: `‖D₂(h)‖₂² ≤ ∫_{h'} |∫ Δ_{h,h'} g|`. -/
theorem step_three (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
    (hαβ : (α - γ) - (β - γ) ≠ 0) (h : G) :
    ∫⁻ x, ‖∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ ≤
      ∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ∂μ := by
  have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hW : Measurable fun p : G × G => V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) p.1 p.2 := by
    simp only [V2, mdiff]
    fun_prop
  have hW1 : ∀ x t, ‖V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t‖ ≤ 1 := fun x t =>
    nle1 (mdiff_le _ hg1 _ _) (mdiff_le _ hb1 _ _)
  have hD2 := meas_param μ hW
  have hΨ : ∀ h', ‖∫ x, ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t *
      conj (V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x (t + h')) ∂μ ∂μ‖ₑ ≤
      ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ := by
    intro h'
    have hF : Measurable fun p : G × G => mdiff (β - γ) (mdiff β b h) h' p.1 *
        mdiff (α - γ) (mdiff α g h) h' (p.1 + ((α - γ) - (β - γ)) • p.2) := by
      simp only [mdiff]
      fun_prop
    have hF1 : ∀ x t, ‖mdiff (β - γ) (mdiff β b h) h' x *
        mdiff (α - γ) (mdiff α g h) h' (x + ((α - γ) - (β - γ)) • t)‖ ≤ 1 := fun x t =>
      nle1 (mdiff_le _ (mdiff_le _ hb1 h) _ _) (mdiff_le _ (mdiff_le _ hg1 h) _ _)
    have hGm : Measurable fun y => mdiff (α - γ) (mdiff α g h) h' y := by
      simp only [mdiff]
      fun_prop
    have e : ∫ x, ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t *
        conj (V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x (t + h')) ∂μ ∂μ =
        (∫ x, mdiff (β - γ) (mdiff β b h) h' x ∂μ) *
          ∫ y, G2 g α (α - γ) h h' y ∂μ := by
      calc _ = ∫ x, ∫ t, mdiff (β - γ) (mdiff β b h) h' (x + (β - γ) • t) *
              mdiff (α - γ) (mdiff α g h) h'
                (x + (β - γ) • t + ((α - γ) - (β - γ)) • t) ∂μ ∂μ :=
            integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun t =>
              pt2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t h'))
        _ = ∫ x, ∫ t, mdiff (β - γ) (mdiff β b h) h' x *
              mdiff (α - γ) (mdiff α g h) h' (x + ((α - γ) - (β - γ)) • t) ∂μ ∂μ :=
            integral_shift μ (F := fun x t => mdiff (β - γ) (mdiff β b h) h' x *
              mdiff (α - γ) (mdiff α g h) h' (x + ((α - γ) - (β - γ)) • t)) hF hF1 (β - γ)
        _ = _ := integral_factor μ _ hGm (hsc _ hαβ)
    rw [e, enorm_mul]
    calc ‖∫ x, mdiff (β - γ) (mdiff β b h) h' x ∂μ‖ₑ * ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ
        ≤ 1 * ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ :=
          mul_le_mul' (en1 (nint1 μ fun x => mdiff_le _ (mdiff_le _ hb1 h) h' x)) le_rfl
      _ = _ := one_mul _
  calc ∫⁻ x, ‖∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ
      = ‖∫ x, (∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ) *
          conj (∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t ∂μ) ∂μ‖ₑ :=
        (Cube.enorm_integral_mul_conj μ hD2 1 fun x => nint1 μ fun t => hW1 x t).symm
    _ = ‖∫ h', ∫ x, ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t *
          conj (V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x (t + h')) ∂μ ∂μ ∂μ‖ₑ := by
        rw [integral_mul_conj_inner μ hW hW1]
    _ ≤ ∫⁻ h', ‖∫ x, ∫ t, V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x t *
          conj (V2 (mdiff α g h) (mdiff β b h) (α - γ) (β - γ) x (t + h')) ∂μ ∂μ‖ₑ ∂μ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ _ := lintegral_mono hΨ

end steps

/-! ### Assembly -/

/-- **Lemma 4.11, first bound, on the circle-type group (1-bounded inputs)**:
`|∫∫ R(x) g(x+αt) b(x+βt) c(x+γt)| ≤ ‖R‖₂ ‖g‖_U`. -/
theorem vonNeumann_one (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
    (R g b c : G → ℂ) (hR : Measurable R) (hg : Measurable g) (hb : Measurable b)
    (hc : Measurable c) (hg1 : ∀ y, ‖g y‖ ≤ 1) (hb1 : ∀ y, ‖b y‖ ≤ 1) (hc1 : ∀ y, ‖c y‖ ≤ 1)
    {α β γ : ℤ} (hα : α ≠ 0) (hαγ : α - γ ≠ 0) (hαβ : (α - γ) - (β - γ) ≠ 0) :
    ‖Phi μ α β γ R g b c‖ₑ ≤ eLpNorm R 2 μ * Cube.unorm μ g := by
  have hconj : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hV : Measurable fun p : G × G => V3 g b c α β γ p.1 p.2 := by
    simp only [V3]
    fun_prop
  have hD := meas_param μ hV
  -- S(h) = ∫_{h'} |∫ Δ_{h,h'} g|²
  have hjoint : Measurable fun q : (G × G) × G => G2 g α (α - γ) q.1.1 q.1.2 q.2 := by
    simp only [G2, mdiff]
    fun_prop
  have hI : Measurable fun q : G × G => ∫ y, G2 g α (α - γ) q.1 q.2 y ∂μ :=
    meas_param μ (F := fun (q : G × G) y => G2 g α (α - γ) q.1 q.2 y) hjoint
  have hS : Measurable fun h => ∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ^ (2 : ℝ) ∂μ :=
    (hI.enorm.pow_const _).lintegral_prod_right'
  set Z := ∫⁻ h, ∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ^ (2 : ℝ) ∂μ ∂μ with hZ
  have hY1 : ∫⁻ x, ‖∫ t, V3 g b c α β γ x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ ≤ Z ^ (1 / 2 / 2 : ℝ) := by
    calc ∫⁻ x, ‖∫ t, V3 g b c α β γ x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ
        ≤ ∫⁻ h, ‖∫ x, ∫ t, V3 g b c α β γ x t * conj (V3 g b c α β γ x (t + h)) ∂μ ∂μ‖ₑ ∂μ :=
          step_one μ g b c hg hb hc hg1 hb1 hc1 α β γ
      _ ≤ ∫⁻ h, (∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ∂μ) ^ (1 / 2 : ℝ) ∂μ :=
          lintegral_mono fun h => (step_two μ g b c hg hb hc hg1 hb1 hc1 α β γ h).trans
            (ENNReal.rpow_le_rpow (step_three μ g b c hg hb hc hg1 hb1 hc1 α β γ hsc hαβ h)
              (by norm_num))
      _ ≤ ∫⁻ h, ((∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^
            (1 / 2 : ℝ) ∂μ :=
          lintegral_mono fun h => ENNReal.rpow_le_rpow (jensen2 μ
            (hI.enorm.comp (measurable_const.prodMk measurable_id)).aemeasurable) (by norm_num)
      _ ≤ (∫⁻ h, (∫⁻ h', ‖∫ y, G2 g α (α - γ) h h' y ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ∂μ) ^
            (1 / 2 : ℝ) := sqrt_jensen μ (hS.pow_const _)
      _ ≤ (Z ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (sqrt_jensen μ hS) (by norm_num)
      _ = Z ^ (1 / 2 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]
          norm_num
  have hZu : Z = ‖Cube.gowers8 μ g‖ₑ := (gowers8_eq_Z μ hsc g hg hg1 hα hαγ).symm
  have hr : eLpNorm R 2 μ = (∫⁻ x, ‖R x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := Cube.eLp2 μ hR
  have e0 : Phi μ α β γ R g b c = ∫ x, R x * ∫ t, V3 g b c α β γ x t ∂μ ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => integral_const_mul _ _)
  rw [e0, hr]
  calc ‖∫ x, R x * ∫ t, V3 g b c α β γ x t ∂μ ∂μ‖ₑ
      ≤ (∫⁻ x, ‖R x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖∫ t, V3 g b c α β γ x t ∂μ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
        enorm_integral_mul_le μ hR hD
    _ ≤ (∫⁻ x, ‖R x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (Z ^ (1 / 2 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hY1 (by norm_num))
    _ = (∫⁻ x, ‖R x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * Cube.unorm μ g := by
        congr 1
        rw [← ENNReal.rpow_mul, hZu]
        unfold Cube.unorm
        norm_num

/-- Scaling the three bounded inputs. -/
theorem Phi_smul (R g b c : G → ℂ) (α β γ : ℤ) (k l m : ℂ) :
    Phi μ α β γ R (fun y => k * g y) (fun y => l * b y) (fun y => m * c y) =
      (k * l * m) * Phi μ α β γ R g b c := by
  unfold Phi
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∫ t, R x * (k * g (x + α • t) * (l * b (x + β • t)) * (m * c (x + γ • t))) ∂μ =
    k * l * m * ∫ t, R x * (g (x + α • t) * b (x + β • t) * c (x + γ • t)) ∂μ
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show R x * (k * g (x + α • t) * (l * b (x + β • t)) * (m * c (x + γ • t))) =
    k * l * m * (R x * (g (x + α • t) * b (x + β • t) * c (x + γ • t)))
  ring

/-- **Lemma 4.11, first bound** (circle average form):
`|∫∫ R(x) g(x+αt) b(x+βt) c(x+γt)| ≤ ‖R‖₂ ‖g‖_U ‖b‖_∞ ‖c‖_∞`, with `‖g‖_∞ ≤ M_g`,
`‖b‖_∞ ≤ M_b`, `‖c‖_∞ ≤ M_c`, all positive. -/
theorem vonNeumann (hsc : ∀ n : ℤ, n ≠ 0 → MeasurePreserving (fun z : G => n • z) μ μ)
    (R g b c : G → ℂ) (hR : Measurable R) (hg : Measurable g) (hb : Measurable b)
    (hc : Measurable c) {Mg Mb Mc : ℝ} (hMg : 0 < Mg) (hMb : 0 < Mb) (hMc : 0 < Mc)
    (hg1 : ∀ y, ‖g y‖ ≤ Mg) (hb1 : ∀ y, ‖b y‖ ≤ Mb) (hc1 : ∀ y, ‖c y‖ ≤ Mc)
    {α β γ : ℤ} (hα : α ≠ 0) (hαγ : α - γ ≠ 0) (hαβ : (α - γ) - (β - γ) ≠ 0) :
    ‖Phi μ α β γ R g b c‖ₑ ≤
      eLpNorm R 2 μ * Cube.unorm μ g * ENNReal.ofReal Mb * ENNReal.ofReal Mc := by
  set g' : G → ℂ := fun y => ((Mg⁻¹ : ℝ) : ℂ) * g y with hg'
  set b' : G → ℂ := fun y => ((Mb⁻¹ : ℝ) : ℂ) * b y with hb'
  set c' : G → ℂ := fun y => ((Mc⁻¹ : ℝ) : ℂ) * c y with hc'
  have scale1 : ∀ {M : ℝ} (hM : 0 < M) {f : G → ℂ} (hf : ∀ y, ‖f y‖ ≤ M) (y : G),
      ‖((M⁻¹ : ℝ) : ℂ) * f y‖ ≤ 1 := by
    intro M hM f hf y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hM.le)]
    calc M⁻¹ * ‖f y‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hf y) (inv_nonneg.2 hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hmain := vonNeumann_one μ hsc R g' b' c' hR (measurable_const.mul hg)
    (measurable_const.mul hb) (measurable_const.mul hc) (scale1 hMg hg1) (scale1 hMb hb1)
    (scale1 hMc hc1) hα hαγ hαβ
  have eg : g = fun y => ((Mg : ℝ) : ℂ) * g' y := by
    funext y
    simp only [hg']
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hMg.ne', Complex.ofReal_one, one_mul]
  have eb : b = fun y => ((Mb : ℝ) : ℂ) * b' y := by
    funext y
    simp only [hb']
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hMb.ne', Complex.ofReal_one, one_mul]
  have ec : c = fun y => ((Mc : ℝ) : ℂ) * c' y := by
    funext y
    simp only [hc']
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hMc.ne', Complex.ofReal_one, one_mul]
  have en : ∀ {M : ℝ}, 0 < M → ‖((M : ℝ) : ℂ)‖ₑ = ENNReal.ofReal M := fun {M} hM => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM.le]
  have hU : Cube.unorm μ g = ENNReal.ofReal Mg * Cube.unorm μ g' := by
    conv_lhs => rw [eg]
    rw [Cube.unorm_const_mul, en hMg]
  have hP : Phi μ α β γ R g b c = ((Mg : ℝ) : ℂ) * ((Mb : ℝ) : ℂ) * ((Mc : ℝ) : ℂ) *
      Phi μ α β γ R g' b' c' := by
    conv_lhs => rw [eg, eb, ec]
    exact Phi_smul μ R g' b' c' α β γ _ _ _
  rw [hP, enorm_mul, enorm_mul, enorm_mul, en hMg, en hMb, en hMc, hU]
  calc ENNReal.ofReal Mg * ENNReal.ofReal Mb * ENNReal.ofReal Mc * ‖Phi μ α β γ R g' b' c'‖ₑ
      ≤ ENNReal.ofReal Mg * ENNReal.ofReal Mb * ENNReal.ofReal Mc *
          (eLpNorm R 2 μ * Cube.unorm μ g') := mul_le_mul' le_rfl hmain
    _ = eLpNorm R 2 μ * (ENNReal.ofReal Mg * Cube.unorm μ g') * ENNReal.ofReal Mb *
          ENNReal.ofReal Mc := by ring

end

/-- **Lemma 4.11, first bound, on `T₁₆`** with its probability Haar measure: multiplication by a
nonzero integer preserves Haar measure on the compact divisible group `T₁₆`. -/
theorem vonNeumann_circle [Fact ((0 : ℝ) < 16)]
    [MeasurableAdd₂ (AddCircle (16 : ℝ))] [MeasurableNeg (AddCircle (16 : ℝ))]
    [MeasurableSub₂ (AddCircle (16 : ℝ))] [MeasurableConstSMul ℤ (AddCircle (16 : ℝ))]
    (R g b c : AddCircle (16 : ℝ) → ℂ) (hR : Measurable R) (hg : Measurable g)
    (hb : Measurable b) (hc : Measurable c) {Mg Mb Mc : ℝ} (hMg : 0 < Mg) (hMb : 0 < Mb)
    (hMc : 0 < Mc) (hg1 : ∀ y, ‖g y‖ ≤ Mg) (hb1 : ∀ y, ‖b y‖ ≤ Mb) (hc1 : ∀ y, ‖c y‖ ≤ Mc)
    {α β γ : ℤ} (hα : α ≠ 0) (hαγ : α - γ ≠ 0) (hαβ : (α - γ) - (β - γ) ≠ 0) :
    ‖Phi AddCircle.haarAddCircle α β γ R g b c‖ₑ ≤
      eLpNorm R 2 AddCircle.haarAddCircle * Cube.unorm AddCircle.haarAddCircle g *
        ENNReal.ofReal Mb * ENNReal.ofReal Mc :=
  vonNeumann _ (fun _ hn => Measure.measurePreserving_zsmul _ hn) R g b c hR hg hb hc hMg hMb
    hMc hg1 hb1 hc1 hα hαγ hαβ

end OpenAI086.Manuscript.VonNeumann

#print axioms OpenAI086.Manuscript.VonNeumann.vonNeumann
