import OpenAI086.Manuscript.Lemma46
import OpenAI086.Manuscript.Lemma410L2

/-!
# Lemma 4.10 on an interval (p. 26)

`Lemma410L2.lean` proves the decomposition on `L²` of a compact group.  The manuscript works on
an interval `I = [a, a+r)` with normalized measure, and extends by zero to define `‖·‖_{U(I)}`.
Here the abstract decomposition is applied to `L²([0,1))` itself:

* `cir g` — restrict `g` to `[0,1)`, extend by zero, and read it on `T₁₆`;
* `J` — the corresponding linear map `L²([0,1)) → L²(T₁₆)`, and `NU0 = ‖J ·‖_U`;
* `N1g`, `dual_general` — the `L¹` seminorm and the duality step for any probability space;
* `finite_combination` — a point of the convex hull is a finite combination with bounded mass;
* `Inverse49 𝒜 η κ` — the statement of Lemma 4.9 on `[0,1)` for a class `𝒜` of functions;
* **`lemma_4_10_unit`**, **`lemma_4_10_interval`** — Lemma 4.10 on `[0,1)` and on `[a, a+r)`,
  with the identity `f = ∑ c_ν φ_ν + u + v` at every point of the interval.
-/

namespace OpenAI086.Manuscript.Decomposition

open MeasureTheory Set VonNeumann
open scoped ENNReal ComplexConjugate

noncomputable section

/-! ### The abstract ingredients on a general probability space -/

section General

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- The normalized `L¹` norm on `L²(ν)`. -/
def N1g : Seminorm ℝ (Lp ℂ 2 ν) :=
  Seminorm.of (fun F => (eLpNorm (F : X → ℂ) 1 ν).toReal)
    (fun F H => by
      have hfin : ∀ K : Lp ℂ 2 ν, eLpNorm (K : X → ℂ) 1 ν < ⊤ := fun K =>
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans_lt (Lp.eLpNorm_lt_top K)
      show (eLpNorm ((F + H : Lp ℂ 2 ν) : X → ℂ) 1 ν).toReal ≤
        (eLpNorm (F : X → ℂ) 1 ν).toReal + (eLpNorm (H : X → ℂ) 1 ν).toReal
      rw [eLpNorm_congr_ae (Lp.coeFn_add F H), ← ENNReal.toReal_add (hfin F).ne (hfin H).ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hfin F, hfin H⟩).ne
        (eLpNorm_add_le le_rfl))
    (fun s F => by
      show (eLpNorm ((s • F : Lp ℂ 2 ν) : X → ℂ) 1 ν).toReal =
        ‖s‖ * (eLpNorm (F : X → ℂ) 1 ν).toReal
      rw [eLpNorm_congr_ae (Lp.coeFn_smul s F), eLpNorm_const_smul, ENNReal.toReal_mul,
        toReal_enorm])

theorem N1g_le_norm (F : Lp ℂ 2 ν) : N1g ν F ≤ ‖F‖ := by
  show (eLpNorm (F : X → ℂ) 1 ν).toReal ≤ ‖F‖
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

theorem lpm (F : Lp ℂ 2 ν) : Measurable (F : X → ℂ) := (Lp.stronglyMeasurable F).measurable

/-- The real inner product as the real part of an integral. -/
theorem inner_eq (V h : Lp ℂ 2 ν) :
    inner ℝ V h = (∫ x, conj ((V : X → ℂ) x) * (h : X → ℂ) x ∂ν).re := by
  have hInt : Integrable (fun x => conj ((V : X → ℂ) x) * (h : X → ℂ) x) ν := by
    have h1 : MemLp (fun x => conj ((V : X → ℂ) x)) 2 ν := by
      refine (Lp.memLp V).of_le (Complex.continuous_conj.measurable.comp
        (lpm ν V)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      show ‖conj ((V : X → ℂ) x)‖ ≤ _
      rw [Complex.norm_conj]
    exact h1.integrable_mul (Lp.memLp h)
  rw [MeasureTheory.L2.inner_def]
  calc ∫ x, inner ℝ ((V : X → ℂ) x) ((h : X → ℂ) x) ∂ν
      = ∫ x, (conj ((V : X → ℂ) x) * (h : X → ℂ) x).re ∂ν :=
        integral_congr_ae (ae_of_all _ fun x => by
          show inner ℝ ((V : X → ℂ) x) ((h : X → ℂ) x) = _
          rw [Complex.inner, mul_comm])
    _ = _ := by
        have h1 := integral_re (𝕜 := ℂ) hInt
        simp only [RCLike.re_to_complex] at h1
        exact h1

/-- From the abstract `L¹`-ball condition to the function-level one. -/
theorem dual_general (h : Lp ℂ 2 ν) {σ : ℝ} (hv : ∀ v : Lp ℂ 2 ν, N1g ν v ≤ σ → inner ℝ v h ≤ 1) :
    ∀ v : X → ℂ, Measurable v → (∃ C, ∀ x, ‖v x‖ ≤ C) → ∫ x, ‖v x‖ ∂ν ≤ σ →
      (∫ x, conj (v x) * h x ∂ν).re ≤ 1 := by
  intro v hvm ⟨C, hC⟩ hint
  have hmem : MemLp v 2 ν := MemLp.of_bound hvm.aestronglyMeasurable C (ae_of_all _ hC)
  have hV := MemLp.coeFn_toLp hmem
  have hN1 : N1g ν (hmem.toLp v) ≤ σ := by
    show (eLpNorm (hmem.toLp v : X → ℂ) 1 ν).toReal ≤ σ
    rw [eLpNorm_congr_ae hV, eLpNorm_one_eq_lintegral_enorm hvm.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_enorm hvm.aestronglyMeasurable]
    exact hint
  have hin := hv _ hN1
  rw [inner_eq] at hin
  have e : ∫ x, conj ((hmem.toLp v : X → ℂ) x) * (h : X → ℂ) x ∂ν =
      ∫ x, conj (v x) * h x ∂ν :=
    integral_congr_ae (hV.mono fun x hx => by
      show conj ((hmem.toLp v : X → ℂ) x) * (h : X → ℂ) x = conj (v x) * h x
      rw [hx])
  rw [e] at hin
  exact hin

/-- **Lemma 4.10 for any seminorm `NU`** on `L²` of a probability space. -/
theorem decomposition_general (NU : Seminorm ℝ (Lp ℂ 2 ν)) (A : Set (Lp ℂ 2 ν)) {σ κ M : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hM0 : 0 < M) (hM : 2 * σ / κ ≤ M)
    (h49 : ∀ g : Lp ℂ 2 ν, (∀ᵐ x ∂ν, ‖(g : X → ℂ) x‖ ≤ 1) → σ ^ 2 < NU g →
      ∃ φ ∈ A, κ ≤ |inner ℝ g φ|)
    (f : Lp ℂ 2 ν) (hf : ‖f‖ ≤ 1) :
    ∃ s ∈ convexHull ℝ (M • (A ∪ -A) ∪ {0}), ∃ u v : Lp ℂ 2 ν,
      f = s + u + v ∧ NU u ≤ σ ∧ N1g ν v ≤ 2 * σ := by
  refine decomposition NU (N1g ν) (N1g_le_norm ν) A hσ hκ hM0 hM ?_ f hf
  intro h hv hU
  have hbd := scaled_le_one ν (lpm ν h) hσ (dual_general ν h hv)
  have hg1 : ∀ᵐ x ∂ν, ‖((σ • h : Lp ℂ 2 ν) : X → ℂ) x‖ ≤ 1 := by
    filter_upwards [Lp.coeFn_smul σ h, hbd] with x hx hb
    rw [hx, Pi.smul_apply, Complex.real_smul]
    exact hb
  have hgU : σ ^ 2 < NU (σ • h) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg hσ.le, sq]
    exact mul_lt_mul_of_pos_left hU hσ
  obtain ⟨φ, hφA, hφ⟩ := h49 (σ • h) hg1 hgU
  refine ⟨φ, hφA, ?_⟩
  rw [real_inner_smul_left, abs_mul, abs_of_pos hσ] at hφ
  rw [div_le_iff₀ hσ, mul_comm]
  exact hφ

end General

/-- **A point of the structured hull is a finite combination of total mass at most `M`.** -/
theorem finite_combination {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hA : A.Nonempty) {M : ℝ} (hM : 0 ≤ M) {s : E}
    (hs : s ∈ convexHull ℝ (M • (A ∪ -A) ∪ {0})) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (φ : ι → E),
      (∀ i, φ i ∈ A) ∧ ∑ i, |c i| ≤ M ∧ s = ∑ i, c i • φ i := by
  obtain ⟨φ0, hφ0⟩ := hA
  obtain ⟨ι, hι, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hs
  have hrep : ∀ i, ∃ (c : ℝ) (φ : E), φ ∈ A ∧ |c| ≤ M ∧ z i = c • φ := by
    intro i
    rcases hz i with h | h
    · obtain ⟨y, hy, hyz⟩ := h
      rcases hy with hy | hy
      · exact ⟨M, y, hy, (abs_of_nonneg hM).le, hyz.symm⟩
      · refine ⟨-M, -y, hy, by rw [abs_neg, abs_of_nonneg hM], ?_⟩
        rw [neg_smul_neg]
        exact hyz.symm
    · refine ⟨0, φ0, hφ0, by rw [abs_zero]; exact hM, ?_⟩
      rw [zero_smul]
      exact h
  choose c φ hφ hc hzc using hrep
  refine ⟨ι, hι, fun i => w i * c i, φ, hφ, ?_, ?_⟩
  · calc ∑ i, |w i * c i| ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hw0 i)]
          exact mul_le_mul_of_nonneg_left (hc i) (hw0 i)
      _ = M := by rw [← Finset.sum_mul, hw1, one_mul]
  · rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hzc i, smul_smul]

/-- The function of a finite sum in `L²`. -/
theorem coeFn_combination {X : Type*} [MeasurableSpace X] (ν : Measure X) {ι : Type}
    (s : Finset ι) (c : ι → ℝ) (Φ : ι → Lp ℂ 2 ν) (φ : ι → X → ℂ)
    (h : ∀ i, (Φ i : X → ℂ) =ᵐ[ν] φ i) :
    ((∑ i ∈ s, c i • Φ i : Lp ℂ 2 ν) : X → ℂ) =ᵐ[ν] fun x => ∑ i ∈ s, (c i : ℂ) * φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine (Lp.coeFn_zero ℂ 2 ν).trans (ae_of_all _ fun x => ?_)
    show (0 : ℂ) = ∑ i ∈ (∅ : Finset ι), (c i : ℂ) * φ i x
    rw [Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • Φ a) (∑ i ∈ s, c i • Φ i), Lp.coeFn_smul (c a) (Φ a), h a,
      ih] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h4, Pi.smul_apply, h3, Complex.real_smul, Finset.sum_insert ha]

/-! ### The unit interval -/

/-- Normalized measure on `[0,1)`. -/
abbrev ν0 : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure ν0 := ⟨by
  rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

variable [Fact ((0 : ℝ) < 16)]

/-- Restrict to `[0,1)`, extend by zero, and read on `T₁₆`. -/
def cir (g : ℝ → ℂ) : T16 → ℂ := Cube.ext16 ((Ico (0 : ℝ) 1).indicator g)

/-- The representative in `(0,16]`. -/
def rp (y : T16) : ℝ := ((AddCircle.measurableEquivIoc (16 : ℝ) 0 y : Ioc (0 : ℝ) (0 + 16)) : ℝ)

theorem cir_apply (g : ℝ → ℂ) (y : T16) : cir g y = (Ico (0 : ℝ) 1).indicator g (rp y) := rfl

theorem cir_measurable {g : ℝ → ℂ} (hg : Measurable g) : Measurable (cir g) :=
  ext16_measurable (hg.indicator measurableSet_Ico)

theorem cir_add (f g : ℝ → ℂ) (y : T16) : cir (f + g) y = cir f y + cir g y := by
  rw [cir_apply, cir_apply, cir_apply]
  by_cases h : rp y ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h, Pi.add_apply]
  · rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_notMem h, add_zero]

theorem cir_const_mul (c : ℂ) (g : ℝ → ℂ) (y : T16) :
    cir (fun x => c * g x) y = c * cir g y := by
  rw [cir_apply, cir_apply]
  by_cases h : rp y ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem cir_L2_le {g : ℝ → ℂ} (hg : Measurable g) : eLpNorm (cir g) 2 hm ≤ eLpNorm g 2 ν0 := by
  have h := Cube.eLpNorm_ext16_le _ (hg.indicator measurableSet_Ico) (cir_measurable hg)
    fun x hx => indicator_of_notMem hx g
  refine h.trans (le_of_eq (eLpNorm_congr_ae ?_))
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact indicator_of_mem hx g

/-- `cir` respects almost-everywhere equality. -/
theorem cir_congr {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g) (h : f =ᵐ[ν0] g) :
    cir f =ᵐ[hm] cir g := by
  set d : ℝ → ℂ := f + fun x => (-1 : ℂ) * g x with hd
  have hdm : Measurable d := hf.add (measurable_const.mul hg)
  have hd0 : d =ᵐ[ν0] fun _ => (0 : ℂ) := h.mono fun x hx => by
    show f x + -1 * g x = 0
    rw [hx]
    ring
  have h1 : eLpNorm d 2 ν0 = 0 := by
    rw [eLpNorm_congr_ae hd0]
    exact eLpNorm_zero'
  have h2 : eLpNorm (cir d) 2 hm = 0 := by
    have h3 := cir_L2_le hdm
    rw [h1] at h3
    exact le_antisymm h3 zero_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 h2] with y hy
  have h4 : cir f y + -1 * cir g y = 0 := by
    rw [← cir_const_mul, ← cir_add]
    exact hy
  linear_combination h4

theorem cir_mem (F : Lp ℂ 2 ν0) : MemLp (cir F) 2 hm :=
  memLp_iff.2 ((cir_L2_le (lpm ν0 F)).trans_lt (Lp.eLpNorm_lt_top F))

/-- The linear map `L²([0,1)) → L²(T₁₆)`. -/
def J : Lp ℂ 2 ν0 →ₗ[ℝ] Lp ℂ 2 hm where
  toFun F := (cir_mem F).toLp (cir F)
  map_add' F H := by
    rw [← MemLp.toLp_add (cir_mem F) (cir_mem H)]
    refine MemLp.toLp_congr _ _ ?_
    refine (cir_congr (lpm ν0 _) ((lpm ν0 F).add (lpm ν0 H)) (Lp.coeFn_add F H)).trans
      (ae_of_all _ fun y => ?_)
    show cir ((F : ℝ → ℂ) + H) y = cir F y + cir H y
    exact cir_add _ _ y
  map_smul' s F := by
    show _ = s • (cir_mem F).toLp (cir F)
    rw [← MemLp.toLp_const_smul s (cir_mem F)]
    refine MemLp.toLp_congr _ _ ?_
    have e : ((s • F : Lp ℂ 2 ν0) : ℝ → ℂ) =ᵐ[ν0] fun x => (s : ℂ) * F x :=
      (Lp.coeFn_smul s F).mono fun x hx => by rw [hx, Pi.smul_apply, Complex.real_smul]
    refine (cir_congr (lpm ν0 _) (measurable_const.mul (lpm ν0 F)) e).trans
      (ae_of_all _ fun y => ?_)
    show cir (fun x => (s : ℂ) * F x) y = s • cir F y
    rw [cir_const_mul, Complex.real_smul]

variable [MeasurableAdd₂ T16] [MeasurableNeg T16] [MeasurableSub₂ T16]
  [(hm : Measure T16).IsNegInvariant]

/-- `‖·‖_{U([0,1))}` on `L²([0,1))`. -/
def NU0 : Seminorm ℝ (Lp ℂ 2 ν0) := (Cube.NU hm).comp J

theorem NU0_eq {F : Lp ℂ 2 ν0} {g : ℝ → ℂ} (hg : Measurable g) (hg2 : eLpNorm g 2 ν0 < ⊤)
    (h : (F : ℝ → ℂ) =ᵐ[ν0] g) : NU0 F = (Cube.unorm hm (cir g)).toReal := by
  show (Cube.unorm hm (((cir_mem F).toLp (cir F) : Lp ℂ 2 hm) : T16 → ℂ)).toReal = _
  congr 1
  exact Cube.unorm_congr_ae hm (Cube.lp_measurable hm _) (cir_measurable hg)
    (Lp.eLpNorm_lt_top _) ((cir_L2_le hg).trans_lt hg2)
    ((MemLp.coeFn_toLp (cir_mem F)).trans (cir_congr (lpm ν0 F) hg h))

/-- **The statement of Lemma 4.9 on `[0,1)`** for a class `𝒜` of functions, threshold `η`, and
correlation bound `κ`. -/
def Inverse49 (𝒜 : Set (ℝ → ℂ)) (η κ : ℝ) : Prop :=
  ∀ g : ℝ → ℂ, Measurable g → (∀ x, ‖g x‖ ≤ 1) → η < (Cube.unorm hm (cir g)).toReal →
    ∃ φ ∈ 𝒜, κ ≤ ‖∫ x, conj (g x) * φ x ∂ν0‖

/-- A class of bounded measurable functions stable under unimodular constants. -/
structure Class (𝒜 : Set (ℝ → ℂ)) : Prop where
  nonempty : 𝒜.Nonempty
  meas : ∀ φ ∈ 𝒜, Measurable φ
  bound : ∀ φ ∈ 𝒜, ∀ x, ‖φ x‖ ≤ 1
  rotate : ∀ φ ∈ 𝒜, ∀ ω : ℂ, ‖ω‖ = 1 → (fun x => ω * φ x) ∈ 𝒜

theorem bounded_mem {φ : ℝ → ℂ} (h : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) : MemLp φ 2 ν0 :=
  MemLp.of_bound h.aestronglyMeasurable 1 (ae_of_all _ hb)

/-- Replace an `L²` function bounded by one almost everywhere by one bounded everywhere. -/
theorem clip {F : ℝ → ℂ} (hF : Measurable F) (h : ∀ᵐ x ∂ν0, ‖F x‖ ≤ 1) :
    ∃ g : ℝ → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ F =ᵐ[ν0] g := by
  have hs : MeasurableSet {x | ‖F x‖ ≤ 1} := measurableSet_le hF.norm measurable_const
  refine ⟨{x | ‖F x‖ ≤ 1}.indicator F, hF.indicator hs, fun x => ?_, h.mono fun x hx => ?_⟩
  · by_cases hx : x ∈ {x | ‖F x‖ ≤ 1}
    · rw [indicator_of_mem hx]
      exact hx
    · rw [indicator_of_notMem hx, norm_zero]
      exact zero_le_one
  · exact (indicator_of_mem (s := {x | ‖F x‖ ≤ 1}) hx F).symm

/-- **Lemma 4.10 on `[0,1)`.** -/
theorem lemma_4_10_unit {𝒜 : Set (ℝ → ℂ)} (h𝒜 : Class 𝒜) {σ κ M : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hM0 : 0 < M) (hM : 2 * σ / κ ≤ M) (h49 : Inverse49 𝒜 (σ ^ 2) κ) {f : ℝ → ℂ}
    (hf : Measurable f) (hf1 : ∀ x, ‖f x‖ ≤ 1) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (φ : ι → ℝ → ℂ) (u v : ℝ → ℂ),
      (∀ i, φ i ∈ 𝒜) ∧ ∑ i, |c i| ≤ M ∧ Measurable u ∧ Measurable v ∧ MemLp u 2 ν0 ∧
        MemLp v 2 ν0 ∧ (∀ x, f x = ∑ i, (c i : ℂ) * φ i x + u x + v x) ∧
          (Cube.unorm hm (cir u)).toReal ≤ σ ∧ (eLpNorm v 1 ν0).toReal ≤ 2 * σ := by
  set A : Set (Lp ℂ 2 ν0) := {Φ | ∃ φ ∈ 𝒜, (Φ : ℝ → ℂ) =ᵐ[ν0] φ} with hA
  have hAne : A.Nonempty := by
    obtain ⟨φ, hφ⟩ := h𝒜.nonempty
    exact ⟨(bounded_mem (h𝒜.meas φ hφ) (h𝒜.bound φ hφ)).toLp φ, φ, hφ, MemLp.coeFn_toLp _⟩
  -- Lemma 4.9 gives the correlation in `L²`, after rotating the atom
  have hinv : ∀ g : Lp ℂ 2 ν0, (∀ᵐ x ∂ν0, ‖(g : ℝ → ℂ) x‖ ≤ 1) → σ ^ 2 < NU0 g →
      ∃ Φ ∈ A, κ ≤ |inner ℝ g Φ| := by
    intro g hg hU
    obtain ⟨g', mg', bg', eg⟩ := clip (lpm ν0 g) hg
    rw [NU0_eq mg' (bounded_mem mg' bg').eLpNorm_lt_top eg] at hU
    obtain ⟨φ, hφ, hcor⟩ := h49 g' mg' bg' hU
    set z : ℂ := ∫ x, conj (g' x) * φ x ∂ν0 with hz
    have hz0 : z ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hcor
      linarith
    have hzn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
    set ω : ℂ := conj z / ((‖z‖ : ℝ) : ℂ) with hω
    have hω1 : ‖ω‖ = 1 := by
      rw [hω, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 hz0)]
    have hφ' := h𝒜.rotate φ hφ ω hω1
    have hmem := bounded_mem (h𝒜.meas _ hφ') (h𝒜.bound _ hφ')
    have hco := MemLp.coeFn_toLp hmem
    refine ⟨hmem.toLp _, ⟨_, hφ', hco⟩, ?_⟩
    have e : ∫ x, conj ((g : ℝ → ℂ) x) * (hmem.toLp _ : ℝ → ℂ) x ∂ν0 = ω * z := by
      rw [hz, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [eg, hco] with x h1 h2
      rw [h1, h2]
      ring
    have e2 : ω * z = ((‖z‖ : ℝ) : ℂ) := by
      rw [hω, div_mul_eq_mul_div, mul_comm (conj z) z, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        div_eq_iff hzn]
      push_cast
      ring
    rw [inner_eq, e, e2, Complex.ofReal_re, abs_of_nonneg (norm_nonneg z)]
    exact hcor
  have hfm := bounded_mem hf hf1
  have hfc := MemLp.coeFn_toLp hfm
  have hfn : ‖hfm.toLp f‖ ≤ 1 := by
    rw [Lp.norm_toLp]
    have h1 : eLpNorm f 2 ν0 ≤ 1 := by
      have h2 := eLpNorm_le_of_ae_bound (p := 2) (μ := ν0) hf.aestronglyMeasurable
        (ae_of_all _ hf1)
      rw [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_one] at h2
      exact h2
    exact ENNReal.toReal_mono ENNReal.one_ne_top h1
  obtain ⟨s, hs, U, V, hdec, hU, hV⟩ :=
    decomposition_general ν0 NU0 A hσ hκ hM0 hM hinv (hfm.toLp f) hfn
  obtain ⟨ι, hι, c, Φ, hΦ, hc, hsum⟩ := finite_combination hAne hM0.le hs
  choose φ hφ𝒜 hφe using hΦ
  -- put the null set of the identity into `v`
  have mS : Measurable fun x => ∑ i, (c i : ℂ) * φ i x :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (h𝒜.meas _ (hφ𝒜 i))
  set v : ℝ → ℂ := fun x => f x - ∑ i, (c i : ℂ) * φ i x - (U : ℝ → ℂ) x with hv
  have mv : Measurable v := (hf.sub mS).sub (lpm ν0 U)
  have hvV : (V : ℝ → ℂ) =ᵐ[ν0] v := by
    have hcomb := coeFn_combination ν0 Finset.univ c Φ φ hφe
    rw [← hsum] at hcomb
    have hdec' : (hfm.toLp f : ℝ → ℂ) =ᵐ[ν0] ((s + U + V : Lp ℂ 2 ν0) : ℝ → ℂ) := by rw [hdec]
    filter_upwards [hcomb, hdec', hfc, Lp.coeFn_add (s + U) V, Lp.coeFn_add s U]
      with x h1 h2 h3 h4 h5
    rw [h3, h4, Pi.add_apply, h5, Pi.add_apply, h1] at h2
    show (V : ℝ → ℂ) x = f x - ∑ i, (c i : ℂ) * φ i x - (U : ℝ → ℂ) x
    rw [h2]
    ring
  refine ⟨ι, hι, c, φ, (U : ℝ → ℂ), v, hφ𝒜, hc, lpm ν0 U, mv, Lp.memLp U,
    (memLp_congr_ae hvV).1 (Lp.memLp V), fun x => ?_, ?_, ?_⟩
  · simp only [hv]
    ring
  · rw [← NU0_eq (F := U) (lpm ν0 U) (Lp.eLpNorm_lt_top U) Filter.EventuallyEq.rfl]
    exact hU
  · rw [← eLpNorm_congr_ae hvV]
    exact hV

/-- **Lemma 4.10 on an interval `I = [a, a+r)`.**  The norms `‖·‖_{U(I)}` and `‖·‖_{1,I}` are read
after the change of variables `x = a + r y`, as in the normalization of the paper; the atoms are
the class `𝒜` in the variable `(x-a)/r`, which for chart atoms is again a class of chart atoms of
quasipolynomial complexity (`Cx.scale`, `translate_exists`). -/
theorem lemma_4_10_interval {𝒜 : Set (ℝ → ℂ)} (h𝒜 : Class 𝒜) {σ κ M : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (hM0 : 0 < M) (hM : 2 * σ / κ ≤ M) (h49 : Inverse49 𝒜 (σ ^ 2) κ) {a r : ℝ}
    (hr : 0 < r) {f : ℝ → ℂ} (hf : Measurable f) (hf1 : ∀ x ∈ Ico a (a + r), ‖f x‖ ≤ 1) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (φ : ι → ℝ → ℂ) (u v : ℝ → ℂ),
      (∀ i, φ i ∈ 𝒜) ∧ ∑ i, |c i| ≤ M ∧ Measurable u ∧ Measurable v ∧
        MemLp (nrm a r u) 2 ν0 ∧ MemLp (nrm a r v) 2 ν0 ∧
          (∀ x ∈ Ico a (a + r), f x = ∑ i, (c i : ℂ) * φ i ((x - a) / r) + u x + v x) ∧
            (Cube.unorm hm (cir (nrm a r u))).toReal ≤ σ ∧
              (eLpNorm (nrm a r v) 1 ν0).toReal ≤ 2 * σ := by
  have hmaff : Measurable fun y : ℝ => a + r * y :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hmaff' : Measurable fun x : ℝ => (x - a) / r :=
    (measurable_id.sub measurable_const).div_const r
  -- the normalized function, set to zero off `[0,1)`
  set F : ℝ → ℂ := (Ico (0 : ℝ) 1).indicator (nrm a r f) with hF
  have mF : Measurable F := (hf.comp hmaff).indicator measurableSet_Ico
  have bF : ∀ y, ‖F y‖ ≤ 1 := by
    intro y
    by_cases hy : y ∈ Ico (0 : ℝ) 1
    · rw [hF, indicator_of_mem hy]
      refine hf1 _ ⟨?_, ?_⟩
      · have := mul_nonneg hr.le hy.1
        linarith
      · have := mul_lt_mul_of_pos_left hy.2 hr
        linarith
    · rw [hF, indicator_of_notMem hy, norm_zero]
      exact zero_le_one
  obtain ⟨ι, hι, c, φ, u, v, h1, h2, mu, mv, hu2, hv2, hid, hU, hV⟩ :=
    lemma_4_10_unit h𝒜 hσ hκ hM0 hM h49 mF bF
  have hback : ∀ g : ℝ → ℂ, nrm a r (fun x => g ((x - a) / r)) = g := by
    intro g
    funext y
    show g ((a + r * y - a) / r) = g y
    rw [add_sub_cancel_left, mul_div_cancel_left₀ y hr.ne']
  refine ⟨ι, hι, c, φ, fun x => u ((x - a) / r), fun x => v ((x - a) / r), h1, h2,
    mu.comp hmaff', mv.comp hmaff', ?_, ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hback]
    exact hu2
  · rw [hback]
    exact hv2
  · have hy : (x - a) / r ∈ Ico (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [hx.1]) hr.le, ?_⟩
      rw [div_lt_one hr]
      linarith [hx.2]
    have h3 := hid ((x - a) / r)
    rw [hF, indicator_of_mem hy] at h3
    have e : nrm a r f ((x - a) / r) = f x := by
      show f (a + r * ((x - a) / r)) = f x
      rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel]
    rw [e] at h3
    exact h3
  · rw [hback]
    exact hU
  · rw [hback]
    exact hV

end

end OpenAI086.Manuscript.Decomposition

#print axioms OpenAI086.Manuscript.Decomposition.lemma_4_10_interval
