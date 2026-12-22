import Mathlib

/-! Lemma 7.1, p.53: exact change of exponents after taking the qth power.
Uses genuine iterated Lebesgue integrals, including infinite magnitudes.
The weighted scalar maximal theorem and the two extrapolations remain open. -/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped ENNReal

def v25Magnitude {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, (f x)^p ∂μ) ^ (1/p)

theorem v25_magnitude_power {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (f : α → ℝ≥0∞) :
    v25Magnitude μ (p/q) (fun x => (f x)^q) = (v25Magnitude μ p f)^q := by
  unfold v25Magnitude
  have h1 : q*(p/q) = p := by field_simp
  have h2 : 1/(p/q) = (1/p)*q := by field_simp
  simp_rw [← ENNReal.rpow_mul, h1, h2]

def v25MixedMagnitude {Y X W : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace W] (μY : Measure Y) (μX : Measure X) (μW : Measure W)
    (p b h : ℝ) (f : Y → X → W → ℝ≥0∞) : ℝ≥0∞ :=
  v25Magnitude μY p (fun y => v25Magnitude μX b (fun x => v25Magnitude μW h (f y x)))

theorem v25_mixed_magnitude_power {Y X W : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableSpace W] (μY : Measure Y) (μX : Measure X) (μW : Measure W)
    (p b h q : ℝ) (hp : 0 < p) (hb : 0 < b) (hh : 0 < h) (hq : 0 < q)
    (f : Y → X → W → ℝ≥0∞) :
    v25MixedMagnitude μY μX μW (p/q) (b/q) (h/q) (fun y x w => (f y x w)^q) =
      (v25MixedMagnitude μY μX μW p b h f)^q := by
  unfold v25MixedMagnitude
  simp_rw [v25_magnitude_power μW h q hh hq, v25_magnitude_power μX b q hb hq,
    v25_magnitude_power μY p q hp hq]

end OpenAI086

/-! V101, exact continuous objects for Lemma 7.1 (paper pp.52–53).
The scalar weighted maximal theorem and Rubio de Francia extrapolation
are NOT proved here. No finite-row proxy is used in the following target.
All new proof bodies are uncompiled candidates. -/
namespace OpenAI086
open MeasureTheory Set
open scoped ENNReal

/-- Uncentered Hardy–Littlewood maximal function of a nonnegative input. -/
noncomputable def v101Maximal (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  sSup {z | ∃ a b : ℝ, a < b ∧ a ≤ y ∧ y ≤ b ∧
    z = (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ x in Icc a b, f x}

noncomputable def v101IntervalAverage (f : ℝ → ℝ≥0∞) (a b : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ x in Icc a b, f x

/-- The supremum in the paper's A_p characteristic. -/
noncomputable def v101ApCharacteristic (p : ℝ) (v : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {z | ∃ a b : ℝ, a < b ∧
    z = v101IntervalAverage v a b *
      (v101IntervalAverage (fun y => (v y)^(-1/(p-1))) a b)^(p-1)}

/-- Actual measurable positive a.e. weights, finite a.e., with finite A_p
characteristic. Local integrability of v and its reciprocal power is
recorded explicitly to avoid degenerate extended-real expressions. -/
def V101Ap (p : ℝ) (v : ℝ → ℝ≥0∞) : Prop :=
  1 < p ∧ Measurable v ∧ (∀ᵐ y ∂(volume : Measure ℝ), 0 < v y ∧ v y < ⊤) ∧
  (∀ a b : ℝ, a < b → (∫⁻ y in Icc a b, v y) < ⊤ ∧
    (∫⁻ y in Icc a b, (v y)^(-1/(p-1))) < ⊤) ∧
  v101ApCharacteristic p v < ⊤

noncomputable def v101WeightedPower (p : ℝ) (v f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y, (f y)^p * v y

noncomputable def v101WeightedMixedNorm {X W : Type*}
    [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) (ν : Measure W) (r s t : ℝ) (v : ℝ → ℝ≥0∞)
    (g : ℝ → X → W → ℝ≥0∞) : ℝ≥0∞ :=
  (v101WeightedPower r v (fun y => v25Magnitude μ s
    (fun ξ => v25Magnitude ν t (g y ξ))))^(1/r)

noncomputable def v101MaximalY {X W : Type*}
    (g : ℝ → X → W → ℝ≥0∞) (y : ℝ) (ξ : X) (w : W) : ℝ≥0∞ :=
  v101Maximal (fun x => g x ξ w) y

/-- Continuous nonnegative formulation of Lemma 7.1. The bound is uniform
in the input and weight except for its A_r characteristic. The type and
measure parameters are universally quantified AFTER the choice of C, so
there is no dependence on the number of atoms (within the chosen universes).
The measurable representative formulation and a.e. extension must be
reviewed before certification of the literal paper theorem. -/
def V101WeightedMixedMaximalGoal (r s t : ℝ) : Prop :=
  1 < r → 1 < s → 1 < t →
  ∃ C : ℝ≥0∞ → ℝ≥0∞, (∀ k < ⊤, C k < ⊤) ∧
    ∀ (X W : Type) [MeasurableSpace X] [MeasurableSpace W]
      (μ : Measure X) (ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (v : ℝ → ℝ≥0∞) (g : ℝ → X → W → ℝ≥0∞),
      V101Ap r v → Measurable (fun z : ℝ × X × W => g z.1 z.2.1 z.2.2) →
      v101WeightedMixedNorm μ ν r s t v (v101MaximalY g) ≤
        C (v101ApCharacteristic r v) * v101WeightedMixedNorm μ ν r s t v g

/-- The precise family-of-pairs premise used in the paper's two
extrapolations, in weighted power rather than norm form. -/
def V101WeightedFamilyBound (p : ℝ)
    (F : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞) → Prop) : Prop :=
  ∃ C : ℝ≥0∞ → ℝ≥0∞, (∀ k < ⊤, C k < ⊤) ∧
    ∀ v, V101Ap p v → ∀ U V, F U V →
      v101WeightedPower p v U ≤ C (v101ApCharacteristic p v) * v101WeightedPower p v V

/-- Explicit open dependency: weighted family extrapolation, not an axiom. -/
def V101RubioDeFranciaInput : Prop :=
  ∀ (F : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞) → Prop) (a₀ a : ℝ),
    1 < a₀ → 1 < a → V101WeightedFamilyBound a₀ F → V101WeightedFamilyBound a F

/-- Scalar weighted maximal input of the proof, still to be established. -/
def V101ScalarWeightedMaximalInput : Prop :=
  ∀ p : ℝ, 1 < p → V101WeightedFamilyBound p
    (fun U V => Measurable V ∧ U = v101Maximal V)

/-- Monotonicity of the actual uncentered maximal function. -/
theorem v101_maximal_mono (f g : ℝ → ℝ≥0∞) (h : ∀ x, f x ≤ g x) (y : ℝ) :
    v101Maximal f y ≤ v101Maximal g y := by
  apply sSup_le
  intro z hz
  obtain ⟨a,b,hab,hay,hyb,rfl⟩ := hz
  calc
    _ ≤ (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ x in Icc a b, g x :=
      _root_.mul_le_mul_right (lintegral_mono h) _
    _ ≤ _ := le_sSup ⟨a,b,hab,hay,hyb,rfl⟩

/-- An exact Tonelli step used at each of the two inner exponents.
Joint measurability of the weighted powers and the section integrals is
explicit, not an assumed mixed-norm estimate. -/
theorem v101_weighted_power_tonelli {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (a : ℝ) (ha : 0 < a)
    (v : ℝ → ℝ≥0∞) (g : ℝ → X → ℝ≥0∞)
    (hm : Measurable (fun z : ℝ × X => (g z.1 z.2)^a * v z.1))
    (hs : ∀ y, Measurable (fun ξ => (g y ξ)^a)) :
    v101WeightedPower a v (fun y => v25Magnitude μ a (g y)) =
      ∫⁻ ξ, v101WeightedPower a v (fun y => g y ξ) ∂μ := by
  unfold v101WeightedPower v25Magnitude
  have hp : (1/a)*a = 1 := by field_simp
  simp_rw [← ENNReal.rpow_mul, hp, ENNReal.rpow_one]
  calc
    _ = ∫⁻ y, ∫⁻ ξ, (g y ξ)^a * v y ∂μ := by
      apply lintegral_congr
      intro y
      exact (lintegral_mul_const _ (hs y)).symm
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

/-- Integrating a uniform section bound at the matching exponent yields
the corresponding inner-norm weighted power bound. This is not an
extrapolation theorem and does not change the norm order. -/
theorem v101_lift_weighted_sections {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (a : ℝ) (ha : 0 < a)
    (v : ℝ → ℝ≥0∞) (g h : ℝ → X → ℝ≥0∞) (C : ℝ≥0∞)
    (hg : Measurable (fun z : ℝ × X => (g z.1 z.2)^a * v z.1))
    (hh : Measurable (fun z : ℝ × X => (h z.1 z.2)^a * v z.1))
    (hgs : ∀ y, Measurable (fun ξ => (g y ξ)^a))
    (hhs : ∀ y, Measurable (fun ξ => (h y ξ)^a))
    (hsection : Measurable (fun ξ => v101WeightedPower a v (fun y => h y ξ)))
    (hbound : ∀ ξ, v101WeightedPower a v (fun y => g y ξ) ≤
      C * v101WeightedPower a v (fun y => h y ξ)) :
    v101WeightedPower a v (fun y => v25Magnitude μ a (g y)) ≤
      C * v101WeightedPower a v (fun y => v25Magnitude μ a (h y)) := by
  rw [v101_weighted_power_tonelli μ a ha v g hg hgs,
      v101_weighted_power_tonelli μ a ha v h hh hhs]
  calc
    _ ≤ ∫⁻ ξ, C * v101WeightedPower a v (fun y => h y ξ) ∂μ :=
      lintegral_mono hbound
    _ = _ := lintegral_const_mul _ hsection

end OpenAI086
#print axioms OpenAI086.v101_maximal_mono
#print axioms OpenAI086.v101_weighted_power_tonelli
#print axioms OpenAI086.v101_lift_weighted_sections

/-! V102: actual two-stage extrapolation of the continuous mixed norm.
The scalar weighted theorem and Rubio de Francia input remain hypotheses;
section measurability is made explicit. The family ranges over every finite
measure space in Type, so the constants cannot depend on its atom count. -/
namespace OpenAI086
open MeasureTheory
open scoped ENNReal

/-- Technical measurability conditions for the Tonelli step, for every
weight at the exponent of the norm being introduced. No inequality is
included in this predicate. -/
def V102LiftMeasurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a : ℝ) (g h : ℝ → X → ℝ≥0∞) : Prop :=
  (∀ y, Measurable (fun ξ => (g y ξ)^a)) ∧
  (∀ y, Measurable (fun ξ => (h y ξ)^a)) ∧
  ∀ v, V101Ap a v →
    Measurable (fun z : ℝ × X => (g z.1 z.2)^a * v z.1) ∧
    Measurable (fun z : ℝ × X => (h z.1 z.2)^a * v z.1) ∧
    Measurable (fun ξ => v101WeightedPower a v (fun y => h y ξ))

/-- A family of inner L^a norms of pairs from F. Its definition quantifies
over the measure space and both functions, not just one fixed stack. -/
def V102LiftFamily (a : ℝ)
    (F : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞) → Prop)
    (U V : ℝ → ℝ≥0∞) : Prop :=
  ∃ (X : Type) (mX : MeasurableSpace X) (μ : @Measure X mX)
    (_ : @IsFiniteMeasure X mX μ) (g h : ℝ → X → ℝ≥0∞),
    (∀ ξ, F (fun y => g y ξ) (fun y => h y ξ)) ∧
    @V102LiftMeasurable X mX μ a g h ∧
    U = (fun y => @v25Magnitude X mX μ a (g y)) ∧
    V = (fun y => @v25Magnitude X mX μ a (h y))

/-- The family bound survives introduction of an inner norm at the same
exponent, with exactly the same characteristic-dependent function C. -/
theorem v102_lift_family_bound (a : ℝ) (ha : 0 < a)
    (F : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞) → Prop)
    (hF : V101WeightedFamilyBound a F) :
    V101WeightedFamilyBound a (V102LiftFamily a F) := by
  obtain ⟨C,hC,hbound⟩ := hF
  refine ⟨C,hC,?_⟩
  intro v hv U V huv
  obtain ⟨X,mX,μ,hm,g,h,hsections,hmeas,rfl,rfl⟩ := huv
  letI : MeasurableSpace X := mX
  letI : IsFiniteMeasure μ := hm
  obtain ⟨hgs,hhs,hweighted⟩ := hmeas
  obtain ⟨hg,hh,hsection⟩ := hweighted v hv
  exact v101_lift_weighted_sections μ a ha v g h
    (C (v101ApCharacteristic a v)) hg hh hgs hhs hsection
    (fun ξ => hbound v hv _ _ (hsections ξ))

abbrev V102ScalarFamily : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞) → Prop :=
  fun U V => Measurable V ∧ U = v101Maximal V

/-- The two extrapolations in the paper (p.53): first t -> s after
integrating in w, then s -> r after integrating in ξ. The resulting
constant is uniform over every space admitted by the lifted families. -/
theorem v102_two_extrapolations (r s t : ℝ) (hr : 1 < r)
    (hs : 1 < s) (ht : 1 < t)
    (hscalar : V101ScalarWeightedMaximalInput)
    (hextrap : V101RubioDeFranciaInput) :
    V101WeightedFamilyBound r
      (V102LiftFamily s (V102LiftFamily t V102ScalarFamily)) := by
  have h₁ := v102_lift_family_bound t (by linarith) V102ScalarFamily (hscalar t ht)
  have h₂ := hextrap (V102LiftFamily t V102ScalarFamily) t s ht hs h₁
  have h₃ := v102_lift_family_bound s (by linarith)
    (V102LiftFamily t V102ScalarFamily) h₂
  exact hextrap (V102LiftFamily s (V102LiftFamily t V102ScalarFamily)) s r hs hr h₃

/-- Membership of the genuine iterated inner norms in the twice-lifted
family. The three analytic measurability conditions are explicit, and
there is no assumed mixed-norm estimate. -/
theorem v102_actual_mixed_pair {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure X) (ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s t : ℝ) (g : ℝ → X → W → ℝ≥0∞)
    (hg : ∀ ξ w, Measurable (fun y => g y ξ w))
    (hinner : ∀ ξ, V102LiftMeasurable ν t
      (fun y w => v101MaximalY g y ξ w) (fun y w => g y ξ w))
    (houter : V102LiftMeasurable μ s
      (fun y ξ => v25Magnitude ν t (v101MaximalY g y ξ))
      (fun y ξ => v25Magnitude ν t (g y ξ))) :
    V102LiftFamily s (V102LiftFamily t V102ScalarFamily)
      (fun y => v25Magnitude μ s (fun ξ => v25Magnitude ν t (v101MaximalY g y ξ)))
      (fun y => v25Magnitude μ s (fun ξ => v25Magnitude ν t (g y ξ))) := by
  refine ⟨X,inferInstance,μ,inferInstance,_,_,?_,houter,rfl,rfl⟩
  intro ξ
  refine ⟨W,inferInstance,ν,inferInstance,_,_,?_,hinner ξ,rfl,rfl⟩
  intro w
  exact ⟨hg ξ w,rfl⟩

/-- Conditional continuous Lemma 7.1, with constants independent of both
auxiliary spaces. This is not yet V101WeightedMixedMaximalGoal: we have
not derived the two LiftMeasurable premises from joint measurability. -/
theorem v102_mixed_maximal_of_weighted_inputs (r s t : ℝ)
    (hr : 1 < r) (hs : 1 < s) (ht : 1 < t)
    (hscalar : V101ScalarWeightedMaximalInput)
    (hextrap : V101RubioDeFranciaInput) :
    ∃ C : ℝ≥0∞ → ℝ≥0∞, (∀ k < ⊤, C k < ⊤) ∧
      ∀ (X W : Type) [MeasurableSpace X] [MeasurableSpace W]
        (μ : Measure X) (ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (v : ℝ → ℝ≥0∞) (g : ℝ → X → W → ℝ≥0∞),
        V101Ap r v → (∀ ξ w, Measurable (fun y => g y ξ w)) →
        (∀ ξ, V102LiftMeasurable ν t
          (fun y w => v101MaximalY g y ξ w) (fun y w => g y ξ w)) →
        V102LiftMeasurable μ s
          (fun y ξ => v25Magnitude ν t (v101MaximalY g y ξ))
          (fun y ξ => v25Magnitude ν t (g y ξ)) →
        v101WeightedMixedNorm μ ν r s t v (v101MaximalY g) ≤
          C (v101ApCharacteristic r v) * v101WeightedMixedNorm μ ν r s t v g := by
  obtain ⟨C,hC,hbound⟩ := v102_two_extrapolations r s t hr hs ht hscalar hextrap
  have hp : 0 < 1/r := by positivity
  refine ⟨fun k => (C k)^(1/r), ?_, ?_⟩
  · intro k hk
    exact (ENNReal.rpow_lt_top_iff_of_pos hp).2 (hC k hk)
  · intro X W _ _ μ ν _ _ v g hv hg hinner houter
    have hm := v102_actual_mixed_pair μ ν s t g hg hinner houter
    have hb := hbound v hv _ _ hm
    unfold v101WeightedMixedNorm
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact ENNReal.rpow_le_rpow hb hp.le

end OpenAI086
#print axioms OpenAI086.v102_lift_family_bound
#print axioms OpenAI086.v102_two_extrapolations
#print axioms OpenAI086.v102_actual_mixed_pair
#print axioms OpenAI086.v102_mixed_maximal_of_weighted_inputs

/-! V103: the actual uncentered maximal operator has a countable rational
interval representation. This supplies the joint measurability premises
of V102, rather than postulating them. All bodies await Lean compilation. -/
namespace OpenAI086
open MeasureTheory Set
open scoped ENNReal
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Closed interval average of the constant one, for positive length. -/
theorem v103_average_one (a b : ℝ) (hab : a < b) :
    v101IntervalAverage (fun _ => 1) a b = 1 := by
  unfold v101IntervalAverage
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, mul_one]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    ENNReal.ofReal_ne_top

/-- The unweighted case is an actual A_p weight, not an extra premise. -/
theorem v103_one_ap (p : ℝ) (hp : 1 < p) : V101Ap p (fun _ => 1) := by
  refine ⟨hp, measurable_const, ?_, ?_, ?_⟩
  · filter_upwards [] with y
    norm_num
  · intro a b hab
    simp [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.ofReal_lt_top]
  · apply lt_of_le_of_lt _ (show (1 : ℝ≥0∞) < ⊤ by simp)
    unfold v101ApCharacteristic
    apply sSup_le
    intro z hz
    obtain ⟨a,b,hab,rfl⟩ := hz
    simp only [ENNReal.one_rpow, v103_average_one a b hab, mul_one]

/-- Countably many rational intervals, using zero for an invalid interval. -/
noncomputable def v103RatMaximal (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ⨆ ab : ℚ × ℚ, if (ab.1 : ℝ) < (ab.2 : ℝ) ∧ y ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ)
    then v101IntervalAverage f (ab.1 : ℝ) (ab.2 : ℝ) else 0

/-- Enlarge a closed interval by rational endpoints at an arbitrarily
small cost in its length. No integrability of f is needed. -/
theorem v103_rational_enlargement (a b ε : ℝ) (hab : a < b) (hε : 0 < ε) :
    ∃ u v : ℚ, (u : ℝ) < a ∧ b < (v : ℝ) ∧
      (v : ℝ) - (u : ℝ) < b-a+ε := by
  obtain ⟨u,hu,hua⟩ := exists_rat_btwn (show a-ε/2 < a by linarith)
  obtain ⟨v,hbv,hv⟩ := exists_rat_btwn (show b < b+ε/2 by linarith)
  exact ⟨u,v,hua,hbv,by linarith⟩

/-- Multiply an interval-average inequality back by its finite positive
length; valid even for infinite integrals. -/
theorem v103_average_mass_le (f : ℝ → ℝ≥0∞) (a b : ℝ) (hab : a < b)
    (S : ℝ≥0∞) (h : v101IntervalAverage f a b ≤ S) :
    (∫⁻ x in Icc a b, f x) ≤ S * ENNReal.ofReal (b-a) := by
  have hl : ENNReal.ofReal (b-a) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have h' := _root_.mul_le_mul_left h (ENNReal.ofReal (b-a))
  unfold v101IntervalAverage at h'
  rwa [mul_right_comm, ENNReal.inv_mul_cancel hl ENNReal.ofReal_ne_top, one_mul] at h'

/-- An elementary real limiting argument for the upper bound on an
extended-real interval mass. Finiteness is deduced, not assumed. -/
theorem v103_mass_limit (I S : ℝ≥0∞) (hS : S ≠ ⊤) (l : ℝ) (hl : 0 ≤ l)
    (h : ∀ ε : ℝ, 0 < ε → I ≤ S * ENNReal.ofReal (l+ε)) :
    I ≤ S * ENNReal.ofReal l := by
  have hi : I ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (h 1 one_pos)
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top)))
  have hr (ε : ℝ) (he : 0 < ε) : I.toReal ≤ S.toReal * (l+ε) := by
    have hh := (ENNReal.toReal_le_toReal hi (ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top)).2 (h ε he)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ l+ε)] using hh
  have hreal : I.toReal ≤ S.toReal*l := by
    by_contra! hbad
    let δ := (I.toReal-S.toReal*l)/(S.toReal+1)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hbad) (by positivity)
    have heq : δ*(S.toReal+1) = I.toReal-S.toReal*l := by
      dsimp [δ]
      field_simp
    nlinarith [hr δ hδ]
  have h' := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal hi, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hS] at h'
  exact h'

/-- Exact rational representation of the real-interval supremum. Closed
intervals can be enlarged, so even boundary points are handled. -/
theorem v103_maximal_eq_rat (f : ℝ → ℝ≥0∞) (y : ℝ) :
    v101Maximal f y = v103RatMaximal f y := by
  classical
  let S := v103RatMaximal f y
  apply le_antisymm
  · change v101Maximal f y ≤ S
    by_cases hS : S = ⊤
    · rw [hS]; exact le_top
    unfold v101Maximal
    apply sSup_le
    intro z hz
    obtain ⟨a,b,hab,hay,hyb,rfl⟩ := hz
    have hm : (∫⁻ x in Icc a b, f x) ≤ S * ENNReal.ofReal (b-a) := by
      apply v103_mass_limit _ S hS _ (sub_nonneg.mpr hab.le)
      intro ε hε
      obtain ⟨u,v,hu,hv,hlen⟩ := v103_rational_enlargement a b ε hab hε
      have huv : (u : ℝ) < (v : ℝ) := hu.trans (hab.trans hv)
      have hy : y ∈ Icc (u : ℝ) (v : ℝ) := ⟨hu.le.trans hay,hyb.trans hv.le⟩
      have hsup : v101IntervalAverage f (u : ℝ) (v : ℝ) ≤ S := by
        have hle := le_iSup (fun ab : ℚ × ℚ => if (ab.1 : ℝ) < (ab.2 : ℝ) ∧
          y ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) then
          v101IntervalAverage f (ab.1 : ℝ) (ab.2 : ℝ) else 0) (u,v)
        simpa [S,v103RatMaximal,huv,hy] using hle
      calc
        _ ≤ ∫⁻ x in Icc (u : ℝ) (v : ℝ), f x := by
          have hs : Icc a b ⊆ Icc (u : ℝ) (v : ℝ) :=
            fun x hx => ⟨hu.le.trans hx.1,hx.2.trans hv.le⟩
          exact lintegral_mono_set hs
        _ ≤ S * ENNReal.ofReal ((v : ℝ)-(u : ℝ)) := v103_average_mass_le f _ _ huv S hsup
        _ ≤ _ := _root_.mul_le_mul_right (ENNReal.ofReal_le_ofReal hlen.le) S
    calc
      _ ≤ (ENNReal.ofReal (b-a))⁻¹ * (S * ENNReal.ofReal (b-a)) := _root_.mul_le_mul_right hm _
      _ = S * ((ENNReal.ofReal (b-a))⁻¹ * ENNReal.ofReal (b-a)) := by ac_rfl
      _ = S := by rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
            ENNReal.ofReal_ne_top, mul_one]
  · unfold v103RatMaximal
    apply iSup_le
    intro ab
    split_ifs with h
    · unfold v101IntervalAverage v101Maximal
      exact le_sSup ⟨_,_,h.1,h.2.1,h.2.2,rfl⟩
    · exact zero_le _

/-- The actual maximal function is measurable, even for an arbitrary
fixed input. Only countably many fixed interval averages occur. -/
theorem v103_maximal_measurable (f : ℝ → ℝ≥0∞) : Measurable (v101Maximal f) := by
  classical
  have he : v101Maximal f = v103RatMaximal f := funext (v103_maximal_eq_rat f)
  rw [he]
  unfold v103RatMaximal
  apply Measurable.iSup
  intro ab
  by_cases h : (ab.1 : ℝ) < (ab.2 : ℝ)
  · simp only [h,true_and]
    first | exact Measurable.ite measurableSet_Icc measurable_const measurable_const | exact measurable_const.ite measurableSet_Icc measurable_const | exact?
  · simp [h]

/-- Joint measurability in y and the parameter x. For fixed rational
endpoints use parameter-dependent Tonelli on the restricted measure. -/
theorem v103_param_maximal_measurable {X : Type*} [MeasurableSpace X]
    (g : ℝ → X → ℝ≥0∞) (hg : Measurable (fun z : ℝ × X => g z.1 z.2)) :
    Measurable (fun z : ℝ × X => v101Maximal (fun y => g y z.2) z.1) := by
  classical
  simp_rw [v103_maximal_eq_rat]
  unfold v103RatMaximal
  apply Measurable.iSup
  intro ab
  by_cases h : (ab.1 : ℝ) < (ab.2 : ℝ)
  · simp only [h,true_and]
    let μ : Measure ℝ := volume.restrict (Icc (ab.1 : ℝ) (ab.2 : ℝ))
    have hs : Measurable (fun z : X × ℝ => g z.2 z.1) := hg.comp measurable_swap
    have hi : Measurable (fun x : X => ∫⁻ y, g y x ∂μ) := by
      first | exact hs.lintegral_prod_right' | exact hs.lintegral_prod_right | exact?
    have hav : Measurable (fun x : X => v101IntervalAverage (fun y => g y x) (ab.1 : ℝ) (ab.2 : ℝ)) :=
      measurable_const.mul hi
    first | exact Measurable.ite (measurable_fst measurableSet_Icc) (hav.comp measurable_snd) measurable_const | exact (hav.comp measurable_snd).ite (measurable_fst measurableSet_Icc) measurable_const | exact?
  · simp [h]

/-- All Tonelli measurability conditions now follow from joint
measurability of the two parameterized functions. -/
theorem v103_lift_measurable_of_joint {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (a : ℝ) (g h : ℝ → X → ℝ≥0∞)
    (hg : Measurable (fun z : ℝ × X => g z.1 z.2))
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) :
    V102LiftMeasurable μ a g h := by
  refine ⟨?_,?_,?_⟩
  · intro y
    exact (hg.comp (measurable_const.prodMk measurable_id)).pow_const a
  · intro y
    exact (hh.comp (measurable_const.prodMk measurable_id)).pow_const a
  · intro v hv
    have hv' := hv.2.1
    have hgw := (hg.pow_const a).mul (hv'.comp measurable_fst)
    have hhw := (hh.pow_const a).mul (hv'.comp measurable_fst)
    refine ⟨hgw,hhw,?_⟩
    have hswap : Measurable (fun z : X × ℝ => (h z.2 z.1)^a * v z.2) := hhw.comp measurable_swap
    unfold v101WeightedPower
    first | exact hswap.lintegral_prod_right' | exact hswap.lintegral_prod_right | exact?

/-- Measurability of the inner L^t norm as a function of its parameter. -/
theorem v103_magnitude_measurable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (ν : Measure W) [IsFiniteMeasure ν] (t : ℝ) (g : X → W → ℝ≥0∞)
    (hg : Measurable (fun z : X × W => g z.1 z.2)) :
    Measurable (fun x => v25Magnitude ν t (g x)) := by
  unfold v25Magnitude
  have hi : Measurable (fun x => ∫⁻ w, (g x w)^t ∂ν) := by
    have hm := hg.pow_const t
    first | exact hm.lintegral_prod_right' | exact hm.lintegral_prod_right | exact?
  exact hi.pow_const _

/-- Exact continuous target from the two standard weighted theorems. The
extra measurability assumptions in V102 are discharged here. The weighted
theorems themselves remain genuine external mathematical obligations. -/
theorem v103_mixed_maximal_goal (r s t : ℝ)
    (hscalar : V101ScalarWeightedMaximalInput) (hextrap : V101RubioDeFranciaInput) :
    V101WeightedMixedMaximalGoal r s t := by
  intro hr hs ht
  obtain ⟨C,hC,hbound⟩ := v102_mixed_maximal_of_weighted_inputs r s t hr hs ht hscalar hextrap
  refine ⟨C,hC,?_⟩
  intro X W _ _ μ ν _ _ v g hv hg
  have hM : Measurable (fun z : ℝ × X × W => v101MaximalY g z.1 z.2.1 z.2.2) :=
    v103_param_maximal_measurable (fun (y : ℝ) (z : X × W) => g y z.1 z.2) hg
  have hfix (ξ : X) : Measurable (fun z : ℝ × W => (z.1,(ξ,z.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hinner : ∀ ξ, V102LiftMeasurable ν t
      (fun y w => v101MaximalY g y ξ w) (fun y w => g y ξ w) :=
    fun ξ => v103_lift_measurable_of_joint ν t _ _ (hM.comp (hfix ξ)) (hg.comp (hfix ξ))
  have hassoc : Measurable (fun z : (ℝ × X) × W => (z.1.1,(z.1.2,z.2))) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have houter := v103_lift_measurable_of_joint μ s
    (fun y ξ => v25Magnitude ν t (v101MaximalY g y ξ))
    (fun y ξ => v25Magnitude ν t (g y ξ))
    (v103_magnitude_measurable ν t _ (hM.comp hassoc))
    (v103_magnitude_measurable ν t _ (hg.comp hassoc))
  exact hbound X W μ ν v g hv (fun ξ w => hg.comp
    (measurable_id.prodMk measurable_const)) hinner houter

end OpenAI086
#print axioms OpenAI086.v103_one_ap
#print axioms OpenAI086.v103_maximal_eq_rat
#print axioms OpenAI086.v103_param_maximal_measurable
#print axioms OpenAI086.v103_mixed_maximal_goal

/-! V107: unweighted Hardy--Littlewood maximal theorem for the actual
real-interval supremum. Proof candidates; compilation is deferred.
The covering argument is on Lebesgue intervals, not on a discrete proxy. -/
namespace OpenAI086
open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- A threefold concentric dilation of a closed interval. -/
def v107Triple (a b : ℝ) : Set ℝ := Icc (2*a-b) (2*b-a)

theorem v107_triple_volume (a b : ℝ) (h : a ≤ b) :
    volume (v107Triple a b) = 3 * ENNReal.ofReal (b-a) := by
  unfold v107Triple
  rw [Real.volume_Icc]
  have he : 2*b-a-(2*a-b) = 3*(b-a) := by ring
  rw [he, ENNReal.ofReal_mul (by norm_num : 0 ≤ (3:ℝ))]
  norm_num

/-- A shorter interval meeting a longer interval lies in its triple. -/
theorem v107_intersect_triple (a b c d : ℝ)
    (hlen : d-c ≤ b-a) (h : ¬ Disjoint (Icc a b) (Icc c d)) :
    Icc c d ⊆ v107Triple a b := by
  rw [Set.not_disjoint_iff] at h
  obtain ⟨z,hz,hz'⟩ := h
  intro x hx
  exact ⟨by linarith [hz.1,hz.2,hz'.1,hz'.2,hx.1,hx.2],
    by linarith [hz.1,hz.2,hz'.1,hz'.2,hx.1,hx.2]⟩

/-- Greedy longest-interval selection: disjoint selected intervals
and coverage by their triples. Cardinality induction is independent of
any ordering of the input labels. -/
theorem v107_finite_cover {ι : Type*} [DecidableEq ι]
    (a b : ι → ℝ) (F : Finset ι) :
    ∃ G : Finset ι, G ⊆ F ∧
      (↑G : Set ι).PairwiseDisjoint (fun i => Icc (a i) (b i)) ∧
      (⋃ i ∈ F, Icc (a i) (b i)) ⊆ ⋃ j ∈ G, v107Triple (a j) (b j) := by
  classical
  refine Finset.strongInductionOn F ?_
  intro F ih
  by_cases he : F.Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image F (fun i => b i-a i) he
    let R := (F.erase j).filter (fun i => Disjoint (Icc (a j) (b j)) (Icc (a i) (b i)))
    have hRF : R ⊆ F := fun i hi => Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).1
    have hjR : j ∉ R := by simp [R]
    have hlt : R ⊂ F := Finset.ssubset_iff_subset_ne.mpr
      ⟨hRF,fun h => hjR (h.symm ▸ hj)⟩
    obtain ⟨G,hGR,hd,hcov⟩ := ih R hlt
    refine ⟨insert j G,?_,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hj
      · exact hRF (hGR hi)
    · intro i hi k hk hik
      change i ∈ insert j G at hi
      change k ∈ insert j G at hk
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · exact (hik rfl).elim
        · exact (Finset.mem_filter.mp (hGR hk)).2
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · exact (Finset.mem_filter.mp (hGR hi)).2.symm
        · exact hd hi hk hik
    · intro x hx
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨i,hi,hxi⟩ := hx
      by_cases hdis : Disjoint (Icc (a j) (b j)) (Icc (a i) (b i))
      · have hij : i ≠ j := by
          intro h; subst i
          exact (Set.disjoint_left.mp hdis hxi hxi)
        have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hij,hi⟩,hdis⟩
        have hxR : x ∈ ⋃ k ∈ R, Icc (a k) (b k) := by
          simp only [mem_iUnion]; exact ⟨i,hiR,hxi⟩
        have hh := hcov hxR
        simp only [mem_iUnion] at hh
        obtain ⟨k,hk,hxk⟩ := hh
        exact ⟨k,Finset.mem_insert_of_mem hk,hxk⟩
      · exact ⟨j,Finset.mem_insert_self _ _,v107_intersect_triple _ _ _ _ (hmax i hi) hdis hxi⟩
  · have h : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    subst F
    simp

/-- Recover a lower bound on interval mass from a large average. -/
theorem v107_large_average_mass (f : ℝ → ℝ≥0∞) (a b : ℝ) (hab : a < b)
    (lam : ℝ≥0∞) (h : lam < v101IntervalAverage f a b) :
    lam * ENNReal.ofReal (b-a) ≤ ∫⁻ x in Icc a b, f x := by
  have hl : ENNReal.ofReal (b-a) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hm := _root_.mul_le_mul_left h.le (ENNReal.ofReal (b-a))
  unfold v101IntervalAverage at hm
  rwa [mul_right_comm, ENNReal.inv_mul_cancel hl ENNReal.ofReal_ne_top, one_mul] at hm

/-- A finite union of high-average intervals has measure at most
3/lam times the mass on the entire line. -/
theorem v107_finite_weak (f : ℝ → ℝ≥0∞) (lam : ℝ≥0∞)
    (hlam : lam ≠ 0) (hlamf : lam ≠ ⊤) {ι : Type*} [DecidableEq ι]
    (a b : ι → ℝ) (F : Finset ι) (hab : ∀ i ∈ F, a i < b i)
    (hhigh : ∀ i ∈ F, lam < v101IntervalAverage f (a i) (b i)) :
    volume (⋃ i ∈ F, Icc (a i) (b i)) ≤ 3 * lam⁻¹ * ∫⁻ x, f x := by
  classical
  obtain ⟨G,hGF,hd,hcov⟩ := v107_finite_cover a b F
  have hmass : (∑ i ∈ G, lam * ENNReal.ofReal (b i-a i)) ≤ ∫⁻ x, f x := by
    calc
      _ ≤ ∑ i ∈ G, ∫⁻ x in Icc (a i) (b i), f x :=
        Finset.sum_le_sum (fun i hi => v107_large_average_mass f _ _ (hab i (hGF hi)) lam (hhigh i (hGF hi)))
      _ = ∫⁻ x in ⋃ i ∈ G, Icc (a i) (b i), f x :=
        (lintegral_biUnion_finset hd (fun _ _ => measurableSet_Icc) f).symm
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  rw [← Finset.mul_sum] at hmass
  have hlen := _root_.mul_le_mul_right hmass lam⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hlam hlamf, one_mul] at hlen
  calc
    _ ≤ volume (⋃ i ∈ G, v107Triple (a i) (b i)) := measure_mono hcov
    _ ≤ ∑ i ∈ G, volume (v107Triple (a i) (b i)) := by
      first | exact measure_biUnion_finset_le _ _ | exact measure_biUnion_finset_le _ | exact?
    _ = 3 * ∑ i ∈ G, ENNReal.ofReal (b i-a i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i hi => v107_triple_volume _ _ (hab i (hGF hi)).le)
    _ ≤ _ := by rw [mul_assoc]; exact _root_.mul_le_mul_right hlen 3

/-- The exact superlevel set is the union of all high-average rational
closed intervals, not just a.e. equal to it. -/
def v107HighRat (f : ℝ → ℝ≥0∞) (lam : ℝ≥0∞) :=
  {ab : ℚ × ℚ // (ab.1 : ℝ) < (ab.2 : ℝ) ∧
    lam < v101IntervalAverage f (ab.1 : ℝ) (ab.2 : ℝ)}

theorem v107_level_union (f : ℝ → ℝ≥0∞) (lam : ℝ≥0∞) :
    {x | lam < v101Maximal f x} =
      ⋃ i : v107HighRat f lam, Icc (i.1.1 : ℝ) (i.1.2 : ℝ) := by
  classical
  ext x
  rw [mem_setOf_eq, v103_maximal_eq_rat]
  unfold v103RatMaximal
  constructor
  · intro hx
    obtain ⟨ab,hab⟩ := lt_iSup_iff.mp hx
    split_ifs at hab with h
    · exact mem_iUnion.mpr ⟨⟨ab,h.1,hab⟩,h.2⟩
    · exact (not_lt_zero hab).elim
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply lt_of_lt_of_le i.2.2
    have h := le_iSup (fun ab : ℚ × ℚ => if (ab.1 : ℝ) < (ab.2 : ℝ) ∧
      x ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) then v101IntervalAverage f (ab.1 : ℝ) (ab.2 : ℝ) else 0) i.1
    simpa only [if_pos ⟨i.2.1,hi⟩] using h

/-- Continuity from below via the directed family of all finite
subunions. This also covers an empty high-average family. -/
theorem v107_measure_countable_union {ι : Type*} [Countable ι]
    (S : ι → Set ℝ) (hS : ∀ i, MeasurableSet (S i)) :
    volume (⋃ i, S i) = ⨆ F : Finset ι, volume (⋃ i ∈ F, S i) := by
  classical
  let U (F : Finset ι) := ⋃ i ∈ F, S i
  have hmono : Monotone U := by
    intro F G hFG x hx
    simp only [U,mem_iUnion] at hx ⊢
    obtain ⟨i,hi,hxi⟩ := hx
    exact ⟨i,hFG hi,hxi⟩
  have he : (⋃ F : Finset ι, U F) = ⋃ i, S i := by
    ext x; simp only [U,mem_iUnion]
    constructor
    · rintro ⟨F,i,hi,hx⟩; exact ⟨i,hx⟩
    · rintro ⟨i,hx⟩; exact ⟨{i},i,by simp,hx⟩
  rw [← he]
  have hd : Directed (· ⊆ ·) U := fun F G => ⟨F ∪ G,hmono Finset.subset_union_left,hmono Finset.subset_union_right⟩
  exact hd.measure_iUnion

/-- Weak type (1,1) for the original continuous maximal operator. -/
theorem v107_weak11 (f : ℝ → ℝ≥0∞) (lam : ℝ≥0∞) (hlam : lam ≠ 0) (hlamf : lam ≠ ⊤) :
    volume {x | lam < v101Maximal f x} ≤ 3 * lam⁻¹ * ∫⁻ x, f x := by
  classical
  rw [v107_level_union, v107_measure_countable_union _ (fun _ => measurableSet_Icc)]
  apply iSup_le
  intro F
  exact v107_finite_weak f lam hlam hlamf (fun i : v107HighRat f lam => (i.1.1 : ℝ))
    (fun i => (i.1.2 : ℝ)) F (fun i _ => i.2.1) (fun i _ => i.2.2)

/-- Uniform pointwise bound directly from interval averages. -/
theorem v107_maximal_bound (f : ℝ → ℝ≥0∞) (A : ℝ≥0∞)
    (hA : ∀ x, f x ≤ A) (x : ℝ) : v101Maximal f x ≤ A := by
  unfold v101Maximal
  apply sSup_le
  rintro _ ⟨a,b,hab,ha,hb,rfl⟩
  calc
    _ ≤ (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ y in Icc a b, A :=
      _root_.mul_le_mul_right (lintegral_mono hA) _
    _ = A := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      rw [mul_comm A _, ← mul_assoc, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top,one_mul]

/-- Subadditivity for measurable nonnegative inputs. -/
theorem v107_maximal_add (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (x : ℝ) :
    v101Maximal (fun y => f y+g y) x ≤ v101Maximal f x+v101Maximal g x := by
  unfold v101Maximal
  apply sSup_le
  rintro _ ⟨a,b,hab,ha,hb,rfl⟩
  rw [lintegral_add_left hf, mul_add]
  exact add_le_add (le_sSup ⟨a,b,hab,ha,hb,rfl⟩) (le_sSup ⟨a,b,hab,ha,hb,rfl⟩)

/-- Splitting off the bounded part yields the refined distribution
estimate with tail integral rather than the whole L¹ mass. -/
theorem v107_tail_weak (f : ℝ → ℝ≥0∞) (hf : Measurable f) (t : ℝ) (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < v101Maximal f x} ≤
      3 * (ENNReal.ofReal (t/2))⁻¹ * ∫⁻ x in {x | ENNReal.ofReal (t/2) < f x}, f x := by
  classical
  let lam := ENNReal.ofReal (t/2)
  let S := {x | lam < f x}
  let g := S.indicator f
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  have hg : Measurable g := hf.indicator hS
  have hlam : lam ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hlamf : lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf' (x : ℝ) : f x ≤ lam + g x := by
    by_cases hx : x ∈ S
    · simp [g,Set.indicator_of_mem hx]
    · have h : f x ≤ lam := le_of_not_gt hx
      simpa [g,Set.indicator_of_notMem hx] using h
  have hinc : {x | ENNReal.ofReal t < v101Maximal f x} ⊆ {x | lam < v101Maximal g x} := by
    intro x hx
    change ENNReal.ofReal t < v101Maximal f x at hx
    change lam < v101Maximal g x
    by_contra! hbad
    have h := (v101_maximal_mono f (fun y => lam+g y) hf' x).trans
      (v107_maximal_add (fun _ => lam) g measurable_const hg x)
    have hb := h.trans (add_le_add (v107_maximal_bound (fun _ => lam) lam (fun _ => le_rfl) x) hbad)
    have he : lam+lam = ENNReal.ofReal t := by
      dsimp [lam]; rw [← ENNReal.ofReal_add (by linarith : 0 ≤ t/2) (by linarith : 0 ≤ t/2)]
      congr 1; ring
    rw [he] at hb
    exact (not_lt_of_ge hb) hx
  calc
    _ ≤ _ := measure_mono hinc
    _ ≤ 3 * lam⁻¹ * ∫⁻ x, g x := v107_weak11 g lam hlam hlamf
    _ = _ := by rw [show g = S.indicator f from rfl,lintegral_indicator hS]

/-- Distribution integrand arithmetic at positive thresholds. -/
theorem v107_tail_factor (p t : ℝ) (ht : 0 < t) :
    (3 : ℝ≥0∞) * (ENNReal.ofReal (t/2))⁻¹ * ENNReal.ofReal (t^(p-1)) =
      6 * ENNReal.ofReal (t^(p-2)) := by
  have hhalf : 0 < t/2 := by positivity
  have hpow : 0 ≤ t^(p-1) := Real.rpow_nonneg ht.le _
  have hreal : 3 * (t/2)⁻¹ * t^(p-1) = 6*t^(p-2) := by
    have he : t^(p-1) = t^(p-2)*t := by
      calc
        t^(p-1) = t^((p-2)+1) := by congr 1; ring
        _ = t^(p-2)*t := by rw [Real.rpow_add ht,Real.rpow_one]
    rw [he]; field_simp <;> ring
  calc
    _ = ENNReal.ofReal (3 * (t/2)⁻¹ * t^(p-1)) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3*(t/2)⁻¹),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (3:ℝ)), ENNReal.ofReal_inv_of_pos hhalf]
      norm_num
    _ = _ := by rw [hreal,ENNReal.ofReal_mul (by norm_num : 0 ≤ (6:ℝ))]; norm_num

/-- A finite-valued input with bounded maximal function permits the
real-valued layer-cake identity for both the original and density
measures. No weighted maximal theorem is used here. -/
theorem v107_strong_bounded (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) (A : ℝ≥0∞) (hAf : A ≠ ⊤) (hA : ∀ x, f x ≤ A) :
    (∫⁻ x, (v101Maximal f x)^p) ≤
      (ENNReal.ofReal p * 6 * (ENNReal.ofReal (p-1))⁻¹ * (2:ℝ≥0∞)^(p-1)) * ∫⁻ x, (f x)^p := by
  let μ : Measure ℝ := volume.withDensity f
  let F : ℝ → ℝ := fun x => (v101Maximal f x).toReal
  let G : ℝ → ℝ := fun x => 2*(f x).toReal
  have hFtop (x : ℝ) : v101Maximal f x ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (v107_maximal_bound f A hA x) (lt_top_iff_ne_top.mpr hAf))
  have hftop (x : ℝ) : f x ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hA x) (lt_top_iff_ne_top.mpr hAf))
  have hF : Measurable F := (v103_maximal_measurable f).ennreal_toReal
  have hG : Measurable G := measurable_const.mul hf.ennreal_toReal
  have hFp (x : ℝ) : ENNReal.ofReal (F x^p) = (v101Maximal f x)^p := by
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith : 0 ≤ p), ENNReal.ofReal_toReal (hFtop x)]
  have hFlevel (t : ℝ) (ht : 0 < t) : {x | t < F x} = {x | ENNReal.ofReal t < v101Maximal f x} := by
    ext x; change t < (v101Maximal f x).toReal ↔ ENNReal.ofReal t < v101Maximal f x
    calc
      _ ↔ ENNReal.ofReal t < ENNReal.ofReal ((v101Maximal f x).toReal) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).symm
      _ ↔ _ := by rw [ENNReal.ofReal_toReal (hFtop x)]
  have hGlevel (t : ℝ) (ht : 0 < t) : {x | t < G x} = {x | ENNReal.ofReal (t/2) < f x} := by
    ext x; change t < 2*(f x).toReal ↔ ENNReal.ofReal (t/2) < f x
    have h : t < 2*(f x).toReal ↔ t/2 < (f x).toReal := by constructor <;> intro hh <;> linarith
    rw [h]
    calc
      _ ↔ ENNReal.ofReal (t/2) < ENNReal.ofReal ((f x).toReal) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith : 0 ≤ t/2)).symm
      _ ↔ _ := by rw [ENNReal.ofReal_toReal (hftop x)]
  have hdist (t : ℝ) (ht : 0 < t) :
      volume {x | t < F x} * ENNReal.ofReal (t^(p-1)) ≤
        6 * (μ {x | t < G x} * ENNReal.ofReal (t^(p-2))) := by
    rw [hFlevel t ht,hGlevel t ht]
    have hs : MeasurableSet {x | ENNReal.ofReal (t/2) < f x} := measurableSet_lt measurable_const hf
    rw [show μ = volume.withDensity f from rfl,withDensity_apply _ hs]
    calc
      _ ≤ (3*(ENNReal.ofReal (t/2))⁻¹ * ∫⁻ x in {x | ENNReal.ofReal (t/2) < f x}, f x) *
          ENNReal.ofReal (t^(p-1)) := _root_.mul_le_mul_left (v107_tail_weak f hf t ht) _
      _ = _ := by rw [mul_right_comm (3*(ENNReal.ofReal (t/2))⁻¹), ← mul_assoc,
          v107_tail_factor p t ht]; ac_rfl
  have hGcake := lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (f := G) (Filter.Eventually.of_forall (fun x => by dsimp [G]; positivity)) hG.aemeasurable
    (sub_pos.mpr hp)
  have hFcake := lintegral_rpow_eq_lintegral_meas_lt_mul volume
    (f := F) (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) hF.aemeasurable
    (lt_trans zero_lt_one hp)
  have hGint : (∫⁻ t in Ioi (0:ℝ), μ {x | t < G x} * ENNReal.ofReal (t^(p-2))) =
      (ENNReal.ofReal (p-1))⁻¹ * ∫⁻ x, ENNReal.ofReal (G x^(p-1)) ∂μ := by
    have he : p-1-1 = p-2 := by ring
    rw [he] at hGcake
    rw [hGcake,← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp)).ne' ENNReal.ofReal_ne_top,one_mul]
  have hpow (x : ℝ) : f x * ENNReal.ofReal (G x^(p-1)) = (2:ℝ≥0∞)^(p-1) * (f x)^p := by
    have he : ENNReal.ofReal (G x) = 2*f x := by
      dsimp [G]; rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),ENNReal.ofReal_toReal (hftop x)]; norm_num
    rw [ENNReal.ofReal_rpow_of_nonneg (by dsimp [G]; positivity) (by linarith : 0 ≤ p-1),he,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p-1)]
    calc
      _ = (2:ℝ≥0∞)^(p-1) * ((f x)^1*(f x)^(p-1)) := by simp [mul_assoc,mul_left_comm,mul_comm]
      _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0 ≤ (1:ℝ)) (by linarith : 0 ≤ p-1)]; congr 2; ring
  calc
    _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0:ℝ), volume {x | t < F x} * ENNReal.ofReal (t^(p-1)) := by
      simpa only [hFp] using hFcake
    _ ≤ ENNReal.ofReal p * (∫⁻ t in Ioi (0:ℝ), 6 * (μ {x | t < G x} * ENNReal.ofReal (t^(p-2)))) := by
      apply _root_.mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hdist t ht
    _ = ENNReal.ofReal p * (6 * ((ENNReal.ofReal (p-1))⁻¹ * ∫⁻ x, ENNReal.ofReal (G x^(p-1)) ∂μ)) := by
      rw [lintegral_const_mul' _ _ (by norm_num : (6:ℝ≥0∞) ≠ ⊤),hGint]
    _ = _ := by
      rw [show μ = volume.withDensity f from rfl, lintegral_withDensity_eq_lintegral_mul volume hf
        (ENNReal.measurable_ofReal.comp (hG.pow_const _))]
      simp only [Pi.mul_apply,hpow]
      rw [lintegral_const_mul _ (hf.pow_const _)]
      ac_rfl

end
end OpenAI086

namespace OpenAI086
open MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- The actual maximal operator commutes with increasing measurable
nonnegative input sequences, by monotone convergence on each interval. -/
theorem v107_maximal_iSup (g : ℕ → ℝ → ℝ≥0∞) (hg : ∀ n, Measurable (g n))
    (hm : Monotone g) (x : ℝ) :
    v101Maximal (fun y => ⨆ n, g n y) x = ⨆ n, v101Maximal (g n) x := by
  apply le_antisymm
  · unfold v101Maximal
    apply sSup_le
    rintro z ⟨a,b,hab,ha,hb,rfl⟩
    rw [lintegral_iSup hg hm, ENNReal.mul_iSup]
    apply iSup_le
    intro n
    exact le_trans (le_sSup ⟨a,b,hab,ha,hb,rfl⟩) (le_iSup _ n)
  · apply iSup_le
    intro n
    exact v101_maximal_mono _ _ (fun y => le_iSup (fun k => g k y) n) x

/-- Positive powers commute with suprema in the extended nonnegative reals. -/
theorem v107_rpow_iSup {ι : Type*} (g : ι → ℝ≥0∞) (p : ℝ) (hp : 0 < p) :
    (⨆ i, g i)^p = ⨆ i, (g i)^p := by
  apply le_antisymm
  · let S := ⨆ i, (g i)^p
    have h : (⨆ i, g i) ≤ S^p⁻¹ := by
      apply iSup_le
      intro i
      apply (ENNReal.rpow_le_rpow_iff hp).1
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',ENNReal.rpow_one]
      exact le_iSup (fun j => (g j)^p) i
    have hh := ENNReal.rpow_le_rpow h hp.le
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',ENNReal.rpow_one] at hh
    exact hh
  · exact iSup_le (fun i => ENNReal.rpow_le_rpow (le_iSup g i) hp.le)

/-- The bounded truncations exhaust every extended nonnegative real,
including infinity. -/
theorem v107_trunc_sup (a : ℝ≥0∞) : (⨆ n : ℕ, min a (n:ℝ≥0∞)) = a := by
  apply le_antisymm (iSup_le fun n => min_le_left _ _)
  by_contra! h
  let S := ⨆ n : ℕ, min a (n:ℝ≥0∞)
  have hS : S ≠ ⊤ := ne_of_lt (h.trans_le le_top)
  have hex : ∃ n : ℕ, S < (n:ℝ≥0∞) := by
    obtain ⟨n,hn⟩ := exists_nat_gt S.toReal
    refine ⟨n,?_⟩
    calc
      S = ENNReal.ofReal S.toReal := (ENNReal.ofReal_toReal hS).symm
      _ < ENNReal.ofReal (n:ℝ) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg _)).2 hn
      _ = (n:ℝ≥0∞) := by simp
  obtain ⟨n,hn⟩ := hex
  exact (not_lt_of_ge (le_iSup (fun k : ℕ => min a (k:ℝ≥0∞)) n)) (lt_min h hn)

/-- Strong power constant, finite for every p>1. -/
def v107StrongConstant (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal p * 6 * (ENNReal.ofReal (p-1))⁻¹ * (2:ℝ≥0∞)^(p-1)

theorem v107_strong_constant_finite (p : ℝ) (hp : 1 < p) : v107StrongConstant p < ⊤ := by
  unfold v107StrongConstant
  apply lt_top_iff_ne_top.mpr
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp)).ne'))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith : 0 ≤ p-1) (by norm_num : (2:ℝ≥0∞) ≠ ⊤))

/-- Full strong unweighted scalar power estimate, with no weak-type or
weighted maximal estimate supplied as a theorem parameter. -/
theorem v107_strong_unweighted (p : ℝ) (hp : 1 < p) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, (v101Maximal f x)^p) ≤ v107StrongConstant p * ∫⁻ x, (f x)^p := by
  let g (n : ℕ) (x : ℝ) := min (f x) (n:ℝ≥0∞)
  have hg (n : ℕ) : Measurable (g n) := hf.min measurable_const
  have hm : Monotone g := fun i j hij x => min_le_min le_rfl (by exact_mod_cast hij)
  have he : f = (fun x => ⨆ n, g n x) := funext (fun x => (v107_trunc_sup (f x)).symm)
  have hmax (x : ℝ) : v101Maximal f x = ⨆ n, v101Maximal (g n) x := by
    conv_lhs => rw [he]
    exact v107_maximal_iSup g hg hm x
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  calc
    _ = ∫⁻ x, ⨆ n, (v101Maximal (g n) x)^p := by
      apply lintegral_congr
      intro x
      rw [hmax x,v107_rpow_iSup _ p hp0]
    _ = ⨆ n, ∫⁻ x, (v101Maximal (g n) x)^p := by
      apply lintegral_iSup
      · intro n; exact (v103_maximal_measurable (g n)).pow_const _
      · intro i j hij x
        exact ENNReal.rpow_le_rpow (v101_maximal_mono _ _ (hm hij) x) hp0.le
    _ ≤ _ := by
      apply iSup_le
      intro n
      calc
        _ ≤ v107StrongConstant p * ∫⁻ x, (g n x)^p :=
          v107_strong_bounded p hp (g n) (hg n) (n:ℝ≥0∞) (by simp) (fun x => min_le_right _ _)
        _ ≤ _ := _root_.mul_le_mul_right (lintegral_mono (fun x => ENNReal.rpow_le_rpow (min_le_left _ _) hp0.le)) _

end
end OpenAI086
