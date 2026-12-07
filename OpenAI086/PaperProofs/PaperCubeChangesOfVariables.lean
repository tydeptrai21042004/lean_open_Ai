import Mathlib

/-! The two four-coordinate Haar changes of variables in Lemma 4.8
(p. 23). These explicit inverses work in every additive commutative group,
including the torus. Measure preservation and cube Cauchy–Schwarz remain open. -/
namespace OpenAI086

/-- The vertices 000,100,010,001 of the three-dimensional cube. -/
def v18CubeLow {G : Type*} [AddCommGroup G] (z : G × G × G × G) :
    G × G × G × G :=
  (z.1, z.1+z.2.1, z.1+z.2.2.1, z.1+z.2.2.2)

def v18CubeLowInv {G : Type*} [AddCommGroup G] (w : G × G × G × G) :
    G × G × G × G :=
  (w.1, w.2.1-w.1, w.2.2.1-w.1, w.2.2.2-w.1)

/-- The complementary vertices 111,011,101,110. -/
def v18CubeHigh {G : Type*} [AddCommGroup G] (z : G × G × G × G) :
    G × G × G × G :=
  (z.1+z.2.1+z.2.2.1+z.2.2.2, z.1+z.2.2.1+z.2.2.2,
    z.1+z.2.1+z.2.2.2, z.1+z.2.1+z.2.2.1)

def v18CubeHighInv {G : Type*} [AddCommGroup G] (w : G × G × G × G) :
    G × G × G × G :=
  (w.2.1+w.2.2.1+w.2.2.2-w.1-w.1,
    w.1-w.2.1, w.1-w.2.2.1, w.1-w.2.2.2)

theorem v18_cube_low_left_inverse {G : Type*} [AddCommGroup G]
    (z : G × G × G × G) : v18CubeLowInv (v18CubeLow z) = z := by
  rcases z with ⟨x,a,b,c⟩
  simp only [v18CubeLow, v18CubeLowInv, Prod.mk.injEq]
  (try constructor) <;> (try constructor) <;> (try constructor) <;> abel

theorem v18_cube_low_right_inverse {G : Type*} [AddCommGroup G]
    (w : G × G × G × G) : v18CubeLow (v18CubeLowInv w) = w := by
  rcases w with ⟨x,a,b,c⟩
  simp only [v18CubeLow, v18CubeLowInv, Prod.mk.injEq]
  (try constructor) <;> (try constructor) <;> (try constructor) <;> abel

theorem v18_cube_high_left_inverse {G : Type*} [AddCommGroup G]
    (z : G × G × G × G) : v18CubeHighInv (v18CubeHigh z) = z := by
  rcases z with ⟨x,a,b,c⟩
  simp only [v18CubeHigh, v18CubeHighInv, Prod.mk.injEq]
  (try constructor) <;> (try constructor) <;> (try constructor) <;> abel

theorem v18_cube_high_right_inverse {G : Type*} [AddCommGroup G]
    (w : G × G × G × G) : v18CubeHigh (v18CubeHighInv w) = w := by
  rcases w with ⟨x,a,b,c⟩
  simp only [v18CubeHigh, v18CubeHighInv, Prod.mk.injEq]
  (try constructor) <;> (try constructor) <;> (try constructor) <;> abel

end OpenAI086

namespace OpenAI086
open scoped BigOperators

/-- The two maps in Lemma 4.8 are genuine equivalences; this lets finite
cube sums change variables without any assumption on the input functions. -/
def v238CubeLowEquiv {G : Type*} [AddCommGroup G] : (G × G × G × G) ≃ (G × G × G × G) where
  toFun := v18CubeLow
  invFun := v18CubeLowInv
  left_inv := v18_cube_low_left_inverse
  right_inv := v18_cube_low_right_inverse

def v238CubeHighEquiv {G : Type*} [AddCommGroup G] : (G × G × G × G) ≃ (G × G × G × G) where
  toFun := v18CubeHigh
  invFun := v18CubeHighInv
  left_inv := v18_cube_high_left_inverse
  right_inv := v18_cube_high_right_inverse

theorem v238_cube_low_sum {G R : Type*} [AddCommGroup G] [Fintype G] [AddCommMonoid R]
    (f : G × G × G × G → R) : (∑ z, f (v18CubeLow z)) = ∑ z, f z := by
  exact Equiv.sum_comp (v238CubeLowEquiv (G:=G)) f

theorem v238_cube_high_sum {G R : Type*} [AddCommGroup G] [Fintype G] [AddCommMonoid R]
    (f : G × G × G × G → R) : (∑ z, f (v18CubeHigh z)) = ∑ z, f z := by
  exact Equiv.sum_comp (v238CubeHighEquiv (G:=G)) f

/-- Quantitative telescoping for the actual bounded eight-vertex product
(and any finite number of vertices). The continuous/discrete measure
transfer in Lemma 4.9 still requires its own integration arguments. -/
theorem v238_bounded_product_diff {I : Type*} (s : Finset I) (f g : I → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i)-(∏ i ∈ s, g i)‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfs : ∀ j ∈ s, ‖f j‖ ≤ 1 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hgs : ∀ j ∈ s, ‖g j‖ ≤ 1 := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hF : ‖∏ j ∈ s, f j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) hfs
    have hgi := hg i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    rw [show f i*(∏ j ∈ s, f j)-g i*(∏ j ∈ s, g j) =
      (f i-g i)*(∏ j ∈ s, f j)+g i*((∏ j ∈ s, f j)-(∏ j ∈ s, g j)) by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    have h1 := mul_le_mul_of_nonneg_left hF (norm_nonneg (f i-g i))
    have h2 := mul_le_mul hgi (ih hfs hgs) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa only [mul_one,one_mul] using add_le_add h1 h2

end OpenAI086

#print axioms OpenAI086.v238_cube_low_sum
#print axioms OpenAI086.v238_cube_high_sum
#print axioms OpenAI086.v238_bounded_product_diff

namespace OpenAI086
open MeasureTheory

/-! V238.1: Haar measure on the four actual cube coordinates. All
measure hypotheses are standard invariance hypotheses (not a premise
that the cube change of variables preserves measure). -/
section HaarCube
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
variable (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant]

noncomputable def v2381CubeMeasure : Measure (G × G × G × G) := μ.prod (μ.prod (μ.prod μ))

/-- The low tetrahedron is a skew product of translations. -/
theorem v2381_low_measure : MeasurePreserving (v18CubeLow (G:=G))
    (v2381CubeMeasure μ) (v2381CubeMeasure μ) := by
  let g : G → (G × G × G) → (G × G × G) :=
    fun x p => (x+p.1,x+p.2.1,x+p.2.2)
  have hg : Measurable (Function.uncurry g) := by
    unfold g Function.uncurry
    fun_prop
  have hm : ∀ᵐ x ∂μ, Measure.map (g x) (μ.prod (μ.prod μ)) = μ.prod (μ.prod μ) := by
    filter_upwards [] with x
    have hx := measurePreserving_add_left μ x
    have hp := hx.prod (hx.prod hx)
    simpa [g, Prod.map] using hp.map_eq
  simpa [v2381CubeMeasure,v18CubeLow,g] using (MeasurePreserving.id μ).skew_product hg hm

/-- Move the base to the opposite corner while retaining the increments. -/
theorem v2381_opposite_base_measure : MeasurePreserving
    (fun z : G × G × G × G => (z.1+z.2.1+z.2.2.1+z.2.2.2,z.2))
    (v2381CubeMeasure μ) (v2381CubeMeasure μ) := by
  let ν := μ.prod (μ.prod μ)
  let g : (G × G × G) → G → G := fun p x => (p.1+p.2.1+p.2.2)+x
  have hg : Measurable (Function.uncurry g) := by
    unfold g Function.uncurry
    fun_prop
  have hm : ∀ᵐ p ∂ν, Measure.map (g p) μ = μ := by
    filter_upwards [] with p
    exact (measurePreserving_add_left μ (p.1+p.2.1+p.2.2)).map_eq
  have h := (MeasurePreserving.id ν).skew_product hg hm
  have h₁ := h.comp (Measure.measurePreserving_swap (μ:=μ) (ν:=ν))
  have h₂ := (Measure.measurePreserving_swap (μ:=ν) (ν:=μ)).comp h₁
  change MeasurePreserving (fun z : G × G × G × G =>
    (g z.2 z.1,z.2)) (μ.prod ν) (μ.prod ν) at h₂
  have he : (fun z : G × G × G × G => (g z.2 z.1,z.2)) =
      fun z => (z.1+z.2.1+z.2.2.1+z.2.2.2,z.2) := by
    funext z
    apply Prod.ext
    · dsimp [g]; abel
    · rfl
  rw [he] at h₂
  exact h₂

variable [μ.IsNegInvariant]

/-- The high tetrahedron is obtained by reversing all three increments
at the opposite corner, then applying the low tetrahedron map. -/
theorem v2381_high_measure : MeasurePreserving (v18CubeHigh (G:=G))
    (v2381CubeMeasure μ) (v2381CubeMeasure μ) := by
  have hn := (MeasurePreserving.id μ).prod
    (μ.measurePreserving_neg.prod (μ.measurePreserving_neg.prod μ.measurePreserving_neg))
  have h := (v2381_low_measure μ).comp (hn.comp (v2381_opposite_base_measure μ))
  change MeasurePreserving (fun z : G × G × G × G =>
    v18CubeLow (z.1+z.2.1+z.2.2.1+z.2.2.2,-z.2.1,-z.2.2.1,-z.2.2.2))
    (v2381CubeMeasure μ) (v2381CubeMeasure μ) at h
  have he : (fun z : G × G × G × G =>
    v18CubeLow (z.1+z.2.1+z.2.2.1+z.2.2.2,-z.2.1,-z.2.2.1,-z.2.2.2)) = v18CubeHigh := by
    funext z
    rcases z with ⟨x,a,b,c⟩
    simp only [v18CubeLow,v18CubeHigh,Prod.mk.injEq]
    (try constructor) <;> (try constructor) <;> (try constructor) <;> abel
  rwa [he] at h

/-- Tensor-product integral of four nonnegative factors. -/
theorem v2381_tensor_integral (f₀ f₁ f₂ f₃ : G → ℝ≥0∞)
    (h₀ : Measurable f₀) (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    (∫⁻ z : G × G × G × G, f₀ z.1 * (f₁ z.2.1 * (f₂ z.2.2.1 * f₃ z.2.2.2)) ∂v2381CubeMeasure μ) =
      (∫⁻ x, f₀ x ∂μ) * ((∫⁻ x, f₁ x ∂μ) * ((∫⁻ x, f₂ x ∂μ) * (∫⁻ x, f₃ x ∂μ))) := by
  unfold v2381CubeMeasure
  rw [lintegral_prod_mul h₀.aemeasurable
    (((h₁.comp measurable_fst).mul (((h₂.comp (measurable_fst.comp measurable_snd))).mul
      (h₃.comp (measurable_snd.comp measurable_snd)))).aemeasurable)]
  rw [lintegral_prod_mul h₁.aemeasurable
    (((h₂.comp measurable_fst).mul (h₃.comp measurable_snd)).aemeasurable),
    lintegral_prod_mul h₂.aemeasurable h₃.aemeasurable]

/-- Actual positive mixed cube bound (the L2 estimate in Lemma 4.8,
before taking complex signs and real-valued norms). This is not the
Gowers–Cauchy–Schwarz inequality for U3. -/
theorem v2381_positive_cube_L2 (f g : Fin 4 → G → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) :
    let A := fun z : G × G × G × G => let y := v18CubeLow z
      f 0 y.1 * (f 1 y.2.1 * (f 2 y.2.2.1 * f 3 y.2.2.2))
    let B := fun z : G × G × G × G => let y := v18CubeHigh z
      g 0 y.1 * (g 1 y.2.1 * (g 2 y.2.2.1 * g 3 y.2.2.2))
    (∫⁻ z, A z * B z ∂v2381CubeMeasure μ) ≤
      ((∫⁻ x, (f 0 x)^2 ∂μ) * ((∫⁻ x, (f 1 x)^2 ∂μ) *
        ((∫⁻ x, (f 2 x)^2 ∂μ) * (∫⁻ x, (f 3 x)^2 ∂μ)))) ^ (1/2:ℝ) *
      ((∫⁻ x, (g 0 x)^2 ∂μ) * ((∫⁻ x, (g 1 x)^2 ∂μ) *
        ((∫⁻ x, (g 2 x)^2 ∂μ) * (∫⁻ x, (g 3 x)^2 ∂μ)))) ^ (1/2:ℝ) := by
  dsimp only
  let T (h : Fin 4 → G → ℝ≥0∞) (z : G × G × G × G) :=
    h 0 z.1 * (h 1 z.2.1 * (h 2 z.2.2.1 * h 3 z.2.2.2))
  have hT (h : Fin 4 → G → ℝ≥0∞) (hh : ∀ i, Measurable (h i)) : Measurable (T h) := by
    unfold T
    exact ((hh 0).comp measurable_fst).mul (((hh 1).comp (measurable_fst.comp measurable_snd)).mul
      (((hh 2).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul
        ((hh 3).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  let A := T f ∘ v18CubeLow
  let B := T g ∘ v18CubeHigh
  have hA : Measurable A := (hT f hf).comp (v2381_low_measure μ).measurable
  have hB : Measurable B := (hT g hg).comp (v2381_high_measure μ).measurable
  have hs (h : Fin 4 → G → ℝ≥0∞) (hh : ∀ i, Measurable (h i)) :
      (∫⁻ z, (T h z)^2 ∂v2381CubeMeasure μ) =
      (∫⁻ x, (h 0 x)^2 ∂μ) * ((∫⁻ x, (h 1 x)^2 ∂μ) *
        ((∫⁻ x, (h 2 x)^2 ∂μ) * (∫⁻ x, (h 3 x)^2 ∂μ))) := by
    simpa [T,mul_pow] using v2381_tensor_integral μ (fun x => (h 0 x)^2)
      (fun x => (h 1 x)^2) (fun x => (h 2 x)^2) (fun x => (h 3 x)^2)
      ((hh 0).pow_const 2) ((hh 1).pow_const 2) ((hh 2).pow_const 2) ((hh 3).pow_const 2)
  have hAsq : (∫⁻ z, (A z)^2 ∂v2381CubeMeasure μ) =
      (∫⁻ z, (T f z)^2 ∂v2381CubeMeasure μ) :=
    (v2381_low_measure μ).lintegral_comp ((hT f hf).pow_const 2)
  have hBsq : (∫⁻ z, (B z)^2 ∂v2381CubeMeasure μ) =
      (∫⁻ z, (T g z)^2 ∂v2381CubeMeasure μ) :=
    (v2381_high_measure μ).lintegral_comp ((hT g hg).pow_const 2)
  have hp : Real.HolderConjugate 2 2 := by
    first | exact Real.HolderConjugate.two_two | norm_num [Real.holderConjugate_iff] | exact?
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (v2381CubeMeasure μ) hp hA.aemeasurable hB.aemeasurable
  rw [← hs f hf, ← hs g hg, ← hAsq, ← hBsq]
  simpa [A,B,T,Function.comp_def,Pi.mul_apply,← ENNReal.rpow_natCast] using h

end HaarCube
end OpenAI086

#print axioms OpenAI086.v2381_low_measure
#print axioms OpenAI086.v2381_opposite_base_measure
#print axioms OpenAI086.v2381_high_measure
#print axioms OpenAI086.v2381_tensor_integral
#print axioms OpenAI086.v2381_positive_cube_L2

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

section CubePerturbation
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- Any measurable increment depending only on the last three variables
leaves the base coordinate Haar-distributed. -/
theorem v2382_vertex_measure (p : G × G × G → G) (hp : Measurable p) :
    MeasurePreserving (fun z : G × G × G × G => p z.2+z.1)
      (v2381CubeMeasure μ) μ := by
  let ν := μ.prod (μ.prod μ)
  let g : (G × G × G) → G → G := fun a x => p a+x
  have hg : Measurable (Function.uncurry g) := (hp.comp measurable_fst).add measurable_snd
  have hm : ∀ᵐ a ∂ν, Measure.map (g a) μ = μ := by
    filter_upwards [] with a
    exact (measurePreserving_add_left μ (p a)).map_eq
  have h := (MeasurePreserving.id ν).skew_product hg hm
  have hproj : MeasurePreserving (Prod.snd : (G × G × G) × G → G) (ν.prod μ) μ := measurePreserving_snd
  exact hproj.comp (h.comp (Measure.measurePreserving_swap (μ:=μ) (ν:=ν)))

/-- The actual eight binary vertices in the same order as the discrete
cube definition; no Riemann-sum or sampling hypothesis. -/
def v2382Vertex (ω : Fin 3 → Fin 2) (z : G × G × G × G) : G :=
  (if ω 0 = 0 then 0 else z.2.1) + (if ω 1 = 0 then 0 else z.2.2.1) +
    (if ω 2 = 0 then 0 else z.2.2.2) + z.1

theorem v2382_binary_vertex (ω : Fin 3 → Fin 2) :
    MeasurePreserving (v2382Vertex (G:=G) ω) (v2381CubeMeasure μ) μ := by
  let p : G × G × G → G := fun z =>
    (if ω 0 = 0 then 0 else z.1) + (if ω 1 = 0 then 0 else z.2.1) +
      (if ω 2 = 0 then 0 else z.2.2)
  have hp : Measurable p := by
    unfold p
    split_ifs <;> fun_prop
  exact v2382_vertex_measure μ p hp

/-- Continuous product perturbation from actual measure-preserving
marginals; in particular this applies to all eight cube vertices. -/
theorem v2382_product_L1 {X I : Type*} [MeasurableSpace X]
    (ν : Measure X) (s : Finset I) (v : I → X → G) (f g : I → G → ℂ)
    (hv : ∀ i ∈ s, MeasurePreserving (v i) ν μ)
    (hf : ∀ i ∈ s, Measurable (f i)) (hg : ∀ i ∈ s, Measurable (g i))
    (hf1 : ∀ i ∈ s, ∀ x, ‖f i x‖ ≤ 1) (hg1 : ∀ i ∈ s, ∀ x, ‖g i x‖ ≤ 1) :
    (∫⁻ z, ENNReal.ofReal ‖(∏ i ∈ s, f i (v i z))-(∏ i ∈ s, g i (v i z))‖ ∂ν) ≤
      ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal ‖f i x-g i x‖ ∂μ := by
  classical
  have hd (i : I) (hi : i ∈ s) : Measurable (fun x => ENNReal.ofReal ‖f i x-g i x‖) :=
    by fun_prop
  calc
    _ ≤ ∫⁻ z, ∑ i ∈ s, ENNReal.ofReal ‖f i (v i z)-g i (v i z)‖ ∂ν := by
      apply lintegral_mono
      intro z
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (v238_bounded_product_diff s
        (fun i => f i (v i z)) (fun i => g i (v i z))
        (fun i hi => hf1 i hi _) (fun i hi => hg1 i hi _))
    _ = ∑ i ∈ s, ∫⁻ z, ENNReal.ofReal ‖f i (v i z)-g i (v i z)‖ ∂ν := by
      rw [lintegral_finset_sum _ (fun i hi => ((hd i hi).comp (hv i hi).measurable).aemeasurable)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hv i hi).lintegral_comp (hd i hi)

/-- The mixed cube integrands are L1-continuous on bounded inputs.
Conjugation of the odd vertices can be incorporated in f and g. -/
theorem v2382_cube_L1 (f g : (Fin 3 → Fin 2) → G → ℂ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hf1 : ∀ i x, ‖f i x‖ ≤ 1) (hg1 : ∀ i x, ‖g i x‖ ≤ 1) :
    (∫⁻ z, ENNReal.ofReal ‖(∏ i, f i (v2382Vertex i z))-(∏ i, g i (v2382Vertex i z))‖
      ∂v2381CubeMeasure μ) ≤ ∑ i, ∫⁻ x, ENNReal.ofReal ‖f i x-g i x‖ ∂μ := by
  exact v2382_product_L1 μ (v2381CubeMeasure μ) Finset.univ v2382Vertex f g
    (fun i _ => v2382_binary_vertex μ i) (fun i _ => hf i) (fun i _ => hg i)
    (fun i _ => hf1 i) (fun i _ => hg1 i)

end CubePerturbation
end OpenAI086

#print axioms OpenAI086.v2382_vertex_measure
#print axioms OpenAI086.v2382_binary_vertex
#print axioms OpenAI086.v2382_product_L1
#print axioms OpenAI086.v2382_cube_L1

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- Specialize the continuous perturbation estimate to the manuscript's
actual conjugated U3 integrand: eight times the one-function L1 error. -/
theorem v2382_raw_cube_L1 {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (f g : G → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    let F := fun (ω : Fin 3 → Fin 2) x => if (∑ i : Fin 3, (ω i).val) % 2 = 0 then f x else star (f x)
    let G' := fun (ω : Fin 3 → Fin 2) x => if (∑ i : Fin 3, (ω i).val) % 2 = 0 then g x else star (g x)
    (∫⁻ z, ENNReal.ofReal ‖(∏ i, F i (v2382Vertex i z))-(∏ i, G' i (v2382Vertex i z))‖
      ∂v2381CubeMeasure μ) ≤ 8*(∫⁻ x, ENNReal.ofReal ‖f x-g x‖ ∂μ) := by
  dsimp only
  let F := fun (ω : Fin 3 → Fin 2) x => if (∑ i : Fin 3, (ω i).val) % 2 = 0 then f x else star (f x)
  let G' := fun (ω : Fin 3 → Fin 2) x => if (∑ i : Fin 3, (ω i).val) % 2 = 0 then g x else star (g x)
  have hF : ∀ i, Measurable (F i) := by
    intro i; unfold F; split_ifs <;> fun_prop
  have hG : ∀ i, Measurable (G' i) := by
    intro i; unfold G'; split_ifs <;> fun_prop
  have hF1 : ∀ i x, ‖F i x‖ ≤ 1 := by
    intro i x; unfold F; split_ifs <;> simpa using hf1 x
  have hG1 : ∀ i x, ‖G' i x‖ ≤ 1 := by
    intro i x; unfold G'; split_ifs <;> simpa using hg1 x
  have hdiff (i : Fin 3 → Fin 2) (x : G) : ‖F i x-G' i x‖ = ‖f x-g x‖ := by
    unfold F G'
    split_ifs <;> simp [← star_sub]
  have h := v2382_cube_L1 μ F G' hF hG hF1 hG1
  simp only [hdiff] at h
  simpa [Fintype.card_fun, nsmul_eq_mul] using h

end OpenAI086

#print axioms OpenAI086.v2382_raw_cube_L1

/-! V238.3–4: continuous diagonal energy, a measure-theoretic Cauchy–Schwarz
step, and the finite reflection iteration. The reflection identities for the
six-variable Haar box and the Riemann-sum limit are separate obligations. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
noncomputable section

section DiagonalEnergy
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

def v2383Face (f : G → ℂ) (a b x : G) : ℂ :=
  f x * star (f (x+a)) * star (f (x+b)) * f (x+a+b)

/-- Exact factorization of the indexed eight-vertex integrand. -/
theorem v2383_cube_face (f : G → ℂ) (x a b c : G) :
    (∏ ω : Fin 3 → Fin 2,
      let z := f (v2382Vertex ω (x,a,b,c))
      if (∑ i : Fin 3, (ω i).val) % 2 = 0 then z else star z) =
    v2383Face f a b x * star (v2383Face f a b (x+c)) := by
  have hu : (Finset.univ : Finset (Fin 3 → Fin 2)) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  rw [hu]
  simp (disch := decide) [Finset.prod_insert, Fin.sum_univ_three, v2382Vertex,
    v2383Face, star_mul, add_assoc, add_comm, add_left_comm] <;> ring

/-- Translation invariance followed by Fubini in iterated form. Unlike
finite sums, these are Bochner integrals with respect to actual Haar measure. -/
theorem v2383_correlation_energy (g : G → ℂ) :
    (∫ x, ∫ c, g x * star (g (x+c)) ∂μ ∂μ) =
      ((‖∫ x, g x ∂μ‖^2 : ℝ) : ℂ) := by
  have ht (x : G) : (∫ c, star (g (x+c)) ∂μ) = star (∫ y, g y ∂μ) := by
    calc
      _ = ∫ c, star (g c) ∂μ := by
        simpa only using (integral_add_left_eq_self (μ:=μ) (f:=fun y => star (g y)) x)
      _ = _ := by exact integral_conj
  simp_rw [integral_const_mul, ht, integral_mul_const]
  change (∫ x, g x ∂μ) * (starRingEnd ℂ) (∫ x, g x ∂μ) = _
  rw [Complex.sq_norm]
  exact Complex.mul_conj _

/-- The cube with integration order a,b,x,c. For bounded measurable
inputs Fubini identifies this with the product-Haar formulation. The
explicit identification with v2381CubeMeasure is not claimed here. -/
def v2383IteratedCube (f : G → ℂ) : ℂ :=
  ∫ a, ∫ b, ∫ x, ∫ c,
    (∏ ω : Fin 3 → Fin 2,
      let z := f (v2382Vertex ω (x,a,b,c))
      if (∑ i : Fin 3, (ω i).val) % 2 = 0 then z else star z) ∂μ ∂μ ∂μ ∂μ

/-- Diagonal U3 energy is a nonnegative real integral of squares. -/
theorem v2383_iterated_cube_energy (f : G → ℂ) :
    v2383IteratedCube μ f =
      ((∫ a, ∫ b, ‖∫ x, v2383Face f a b x ∂μ‖^2 ∂μ ∂μ : ℝ) : ℂ) := by
  unfold v2383IteratedCube
  simp_rw [v2383_cube_face, v2383_correlation_energy μ, integral_complex_ofReal]

theorem v2383_iterated_cube_nonnegative (f : G → ℂ) : 0 ≤ (v2383IteratedCube μ f).re := by
  rw [v2383_iterated_cube_energy, Complex.ofReal_re]
  exact integral_nonneg (fun a => integral_nonneg (fun b => sq_nonneg _))

theorem v2383_iterated_cube_real (f : G → ℂ) : (v2383IteratedCube μ f).im = 0 := by
  rw [v2383_iterated_cube_energy, Complex.ofReal_im]
end DiagonalEnergy

/-- Algebraic discriminant argument, including the zero-energy case.
This avoids division by zero in the continuous Cauchy–Schwarz step. -/
theorem v2383_discriminant (a b c : ℝ) (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a*t^2-2*c*t+b) : c^2 ≤ a*b := by
  by_cases hz : a = 0
  · by_cases hc : c = 0
    · simp [hz,hc]
    · have ht := h ((b+1)/(2*c))
      have he : 2*c*((b+1)/(2*c)) = b+1 := by
        field_simp [hc]
      rw [hz,zero_mul,zero_sub,he] at ht
      linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    have ht := mul_nonneg ha (h (c/a))
    have he : a*(a*(c/a)^2-2*c*(c/a)+b) = a*b-c^2 := by
      field_simp [hz] <;> ring
    rw [he] at ht
    linarith

section Reflection
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Cauchy–Schwarz for actual real integrals, via a nonnegative square.
Only integrability of the three displayed products is needed. -/
theorem v2383_real_integral_cs (ν : Measure X) (u v : X → ℝ)
    (hu : Integrable (fun x => u x ^ 2) ν)
    (hv : Integrable (fun x => v x ^ 2) ν)
    (huv : Integrable (fun x => u x * v x) ν) :
    (∫ x, u x*v x ∂ν)^2 ≤ (∫ x, u x^2 ∂ν)*(∫ x, v x^2 ∂ν) := by
  apply v2383_discriminant _ _ _ (integral_nonneg (fun x => sq_nonneg (u x)))
  intro t
  have hi : 0 ≤ ∫ x, t^2*u x^2-(2*t)*(u x*v x)+v x^2 ∂ν :=
    integral_nonneg (fun x => by nlinarith [sq_nonneg (t*u x-v x)])
  rw [integral_add ((hu.const_mul (t^2)).sub (huv.const_mul (2*t))) hv,
      integral_sub (hu.const_mul (t^2)) (huv.const_mul (2*t)),
      integral_const_mul, integral_const_mul] at hi
  convert hi using 1 <;> ring

/-- Complex Cauchy–Schwarz for the integral of a product of two sections.
In application the sections are the two four-factor box halves. -/
theorem v2383_complex_integral_cs (ν : Measure X) (u v : X → ℂ)
    (hu : Integrable (fun x => ‖u x‖^2) ν)
    (hv : Integrable (fun x => ‖v x‖^2) ν)
    (huv : Integrable (fun x => ‖u x‖*‖v x‖) ν) :
    ‖∫ x, u x*star (v x) ∂ν‖^2 ≤ (∫ x, ‖u x‖^2 ∂ν)*(∫ x, ‖v x‖^2 ∂ν) := by
  have h : ‖∫ x, u x*star (v x) ∂ν‖ ≤ ∫ x, ‖u x‖*‖v x‖ ∂ν := by
    simpa only [norm_mul,norm_star] using
      (norm_integral_le_integral_norm (μ:=ν) (fun x => u x*star (v x)))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (v2383_real_integral_cs ν (fun x => ‖u x‖) (fun x => ‖v x‖) hu hv huv)

/-- Fubini reflection step in iterated-integral form. The reflected box
halves on the right are actual integrals of squared section averages.
To use this for U3, the appropriate six-variable box coordinate
identities and integrability of the sections must also be established. -/
theorem v2383_section_reflection (ν : Measure X) (ρ : Measure Y) (F H : X → Y → ℂ)
    (hF : Integrable (fun x => ‖∫ y, F x y ∂ρ‖^2) ν)
    (hH : Integrable (fun x => ‖∫ y, H x y ∂ρ‖^2) ν)
    (hFH : Integrable (fun x => ‖∫ y, F x y ∂ρ‖*‖∫ y, H x y ∂ρ‖) ν) :
    ‖∫ x, ∫ y, ∫ z, F x y*star (H x z) ∂ρ ∂ρ ∂ν‖^2 ≤
      (∫ x, ‖∫ y, F x y ∂ρ‖^2 ∂ν)*(∫ x, ‖∫ y, H x y ∂ρ‖^2 ∂ν) := by
  simp_rw [integral_const_mul,integral_conj,integral_mul_const]
  exact v2383_complex_integral_cs ν (fun x => ∫ y, F x y ∂ρ)
    (fun x => ∫ y, H x y ∂ρ) hF hH hFH
end Reflection

abbrev V2383Vertex := Fin 3 → Fin 2

def v2383Reflect {A : Type*} (j : Fin 3) (b : Fin 2) (F : V2383Vertex → A) :
    V2383Vertex → A := fun ω => F (fun i => if i=j then b else ω i)

/-- Three successive reflections freeze every coordinate. -/
theorem v2383_reflect_constant {A : Type*} (F : V2383Vertex → A) (a b c : Fin 2) :
    v2383Reflect 2 c (v2383Reflect 1 b (v2383Reflect 0 a F)) =
      fun _ => F ![a,b,c] := by
  funext ω
  unfold v2383Reflect
  congr 1
  funext j
  fin_cases j <;> simp

/-- Pure three-step Cauchy–Schwarz iteration. The reflection inequality
is an explicit premise; this is not yet an unconditional Haar GCS theorem. -/
theorem v2383_reflection_iteration {A : Type*} (L : (V2383Vertex → A) → ℝ)
    (hn : ∀ F, 0 ≤ L F)
    (href : ∀ F j, (L F)^2 ≤ L (v2383Reflect j 0 F)*L (v2383Reflect j 1 F))
    (F : V2383Vertex → A) :
    (L F)^8 ≤ ∏ ω : V2383Vertex, L (fun _ => F ω) := by
  have h4 (G : V2383Vertex → A) : (L G)^4 ≤
      (L (v2383Reflect 2 0 (v2383Reflect 1 0 G))*L (v2383Reflect 2 1 (v2383Reflect 1 0 G)))*
      (L (v2383Reflect 2 0 (v2383Reflect 1 1 G))*L (v2383Reflect 2 1 (v2383Reflect 1 1 G))) := by
    calc
      _ = ((L G)^2)^2 := by ring
      _ ≤ (L (v2383Reflect 1 0 G)*L (v2383Reflect 1 1 G))^2 :=
        pow_le_pow_left₀ (sq_nonneg _) (href G 1) 2
      _ = (L (v2383Reflect 1 0 G))^2*(L (v2383Reflect 1 1 G))^2 := by ring
      _ ≤ _ := mul_le_mul (href _ 2) (href _ 2) (sq_nonneg _) (mul_nonneg (hn _) (hn _))
  have h8 : (L F)^8 ≤ (L (v2383Reflect 0 0 F))^4*(L (v2383Reflect 0 1 F))^4 := by
    calc
      _ = ((L F)^2)^4 := by ring
      _ ≤ (L (v2383Reflect 0 0 F)*L (v2383Reflect 0 1 F))^4 :=
        pow_le_pow_left₀ (sq_nonneg _) (href F 0) 4
      _ = _ := by ring
  refine h8.trans ?_
  have h := mul_le_mul (h4 (v2383Reflect 0 0 F)) (h4 (v2383Reflect 0 1 F))
    (pow_nonneg (hn _) _) (mul_nonneg (mul_nonneg (hn _) (hn _)) (mul_nonneg (hn _) (hn _)))
  simp only [v2383_reflect_constant] at h
  refine h.trans_eq ?_
  have hu : (Finset.univ : Finset V2383Vertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  rw [hu]
  simp (disch := decide) [Finset.prod_insert] <;> ring

/-- Nonnegative eighth roots turn the power form of GCS into its usual
norm form, without an extra strict positivity assumption. -/
theorem v2383_gcs_root {I : Type*} [Fintype I] (x : ℝ) (u : I → ℝ)
    (hx : 0 ≤ x) (hu : ∀ i, 0 ≤ u i)
    (h : x^8 ≤ ∏ i, (u i)^8) : x ≤ ∏ i, u i := by
  rw [← Finset.prod_pow] at h
  by_contra! hbad
  have hprod : 0 ≤ ∏ i, u i := Finset.prod_nonneg (fun i _ => hu i)
  have hstrict : (∏ i, u i)^8 < x^8 := by
    gcongr
  exact (not_lt_of_ge h) hstrict

/-- No wraparound at a vertex of a supported real cube on the circle
of length 16. The integer lift is forced to vanish. -/
theorem v2384_no_wrap (y : ℝ) (k : ℤ) (hy₀ : -3 ≤ y) (hy₁ : y ≤ 4)
    (hz₀ : 0 ≤ y-16*(k:ℝ)) (hz₁ : y-16*(k:ℝ) < 1) : k = 0 := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with h | h
  · have h' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith
  · have h' : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith

/-- The lifted vertices of a supported cube lie in the window used in
the manuscript's no-wrap argument. -/
theorem v2384_vertex_window (x a b c : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (ω : V2383Vertex) :
    -3 ≤ v2382Vertex ω (x,a,b,c) ∧ v2382Vertex ω (x,a,b,c) ≤ 4 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  unfold v2382Vertex
  dsimp
  split_ifs <;> constructor <;> linarith

/-- Integer-grid analogue: supported representatives in [0,L) have no
wraparound within the lifted cube window of the length-16L circle. -/
theorem v2384_discrete_no_wrap (L : ℤ) (hL : 0 < L) (y k : ℤ)
    (hy₀ : -3*L ≤ y) (hy₁ : y ≤ 4*L)
    (hz₀ : 0 ≤ y-16*L*k) (hz₁ : y-16*L*k < L) : k = 0 := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with h | h
  · have h' : k ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left h' (show 0 ≤ 16*L by positivity)
    linarith
  · have h' : 1 ≤ k := by omega
    have hm := mul_le_mul_of_nonneg_left h' (show 0 ≤ 16*L by positivity)
    linarith

/-- Quantitative continuous-to-discrete approximation transfer. The two
perturbation inequalities follow from bounded cube telescoping; the
smooth approximation and grid convergence must be supplied separately. -/
theorem v2384_transfer_error (C D Ca Da : ℂ) (ε η : ℝ)
    (hc : ‖C-Ca‖ ≤ 8*ε) (hd : ‖D-Da‖ ≤ 8*ε) (ha : ‖Ca-Da‖ ≤ η) :
    ‖C-D‖ ≤ 16*ε+η := by
  have he : C-D = (C-Ca)+(Ca-Da)+(Da-D) := by ring
  rw [he]
  have ht := norm_add_le ((C-Ca)+(Ca-Da)) (Da-D)
  have hta := norm_add_le (C-Ca) (Ca-Da)
  rw [norm_sub_rev Da D] at ht
  linarith

end
end OpenAI086

#print axioms OpenAI086.v2383_cube_face
#print axioms OpenAI086.v2383_correlation_energy
#print axioms OpenAI086.v2383_iterated_cube_energy
#print axioms OpenAI086.v2383_iterated_cube_nonnegative
#print axioms OpenAI086.v2383_iterated_cube_real
#print axioms OpenAI086.v2383_discriminant
#print axioms OpenAI086.v2383_real_integral_cs
#print axioms OpenAI086.v2383_complex_integral_cs
#print axioms OpenAI086.v2383_section_reflection
#print axioms OpenAI086.v2383_reflect_constant
#print axioms OpenAI086.v2383_reflection_iteration
#print axioms OpenAI086.v2383_gcs_root
#print axioms OpenAI086.v2384_no_wrap
#print axioms OpenAI086.v2384_vertex_window
#print axioms OpenAI086.v2384_discrete_no_wrap
#print axioms OpenAI086.v2384_transfer_error

namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

/-- Convergence on a dense class plus uniform perturbation control implies
convergence of the original cube averages. This separates the analytic
Riemann-sum limit from the final epsilon argument. -/
theorem v2384_transfer_limit {ι : Type*} (l : Filter ι) (D : ι → ℂ) (C : ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Ca : ℂ, ∃ Da : ι → ℂ,
      ‖C-Ca‖ ≤ 8*ε ∧ (∀ᶠ n in l, ‖D n-Da n‖ ≤ 8*ε) ∧
      Tendsto Da l (𝓝 Ca)) : Tendsto D l (𝓝 C) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨Ca,Da,hC,hD,hlim⟩ := h (δ/64) (by positivity)
  have hsmall := Metric.tendsto_nhds.mp hlim (δ/2) (by positivity)
  filter_upwards [hD,hsmall] with n hn hna
  rw [dist_eq_norm] at hna ⊢
  have ha : ‖Ca-Da n‖ ≤ δ/2 := by
    rw [norm_sub_rev]
    exact hna.le
  have hb := v2384_transfer_error C (D n) Ca (Da n) (δ/64) (δ/2) hC hn ha
  rw [norm_sub_rev] at hb
  linarith

/-- A cell average is close to a chosen sample when the oscillation is
uniformly small. A normalized cell measure is a probability measure. -/
theorem v2384_cell_average {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : X → ℂ) (z : ℂ) (ε : ℝ)
    (hf : Integrable f ν) (h : ∀ᵐ x ∂ν, ‖f x-z‖ ≤ ε) :
    ‖(∫ x, f x ∂ν)-z‖ ≤ ε := by
  have hi : Integrable (fun x => f x-z) ν := hf.sub (integrable_const z)
  have hc : (∫ _ : X, z ∂ν) = z := by simp
  calc
    _ = ‖∫ x, f x-z ∂ν‖ := by rw [integral_sub hf (integrable_const z),hc]
    _ ≤ ∫ x, ‖f x-z‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : X, ε ∂ν := integral_mono_ae hi.norm (integrable_const ε) h
    _ = ε := by simp

/-- Transfer through a positive denominator. Both actual cube limits
must already be proved; the indicator limit is required to be positive. -/
theorem v2384_normalized_limit {ι : Type*} (l : Filter ι) (N D : ι → ℝ)
    (a b : ℝ) (hN : Tendsto N l (𝓝 a)) (hD : Tendsto D l (𝓝 b))
    (hb : 0 < b) : Tendsto (fun n => N n / D n) l (𝓝 (a/b)) := by
  exact hN.div hD hb.ne'

end
end OpenAI086

#print axioms OpenAI086.v2384_transfer_limit
#print axioms OpenAI086.v2384_cell_average
#print axioms OpenAI086.v2384_normalized_limit

/-! V238.5–6. Work directly on the four Haar cube coordinates, rather
than requiring a six-variable box as an intermediate object. For a
reflection in the last increment, Haar translation converts (x,x+c)
to independent variables. The other two axes still require an explicit
permutation/Fubini bridge to a single common functional. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
noncomputable section

section MixedHaar
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- The lower-parity face at a fixed value of the last binary coordinate. -/
def v2385Half (F : V2383Vertex → G → ℂ) (j : Fin 2) (p : G × G) (x : G) : ℂ :=
  F ![0,0,j] x * star (F ![1,0,j] (x+p.1)) *
    star (F ![0,1,j] (x+p.2)) * F ![1,1,j] (x+p.1+p.2)

def v2385Raw (F : V2383Vertex → G → ℂ) (z : G × G × G × G) : ℂ :=
  ∏ ω : V2383Vertex,
    if (∑ i : Fin 3, (ω i).val) % 2 = 0 then F ω (v2382Vertex ω z)
    else star (F ω (v2382Vertex ω z))

/-- Eight actual mixed vertices, not only the diagonal cube. -/
theorem v2385_mixed_face (F : V2383Vertex → G → ℂ) (x a b c : G) :
    v2385Raw F (x,a,b,c) = v2385Half F 0 (a,b) x * star (v2385Half F 1 (a,b) (x+c)) := by
  have hu : (Finset.univ : Finset V2383Vertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  unfold v2385Raw
  rw [hu]
  simp (disch := decide) [Finset.prod_insert, Fin.sum_univ_three, v2382Vertex,
    v2385Half, star_mul, add_assoc, add_comm, add_left_comm] <;> ring

/-- A single Haar translation removes the last increment, for arbitrary
mixed faces. This uses total Bochner integrals; no section identities
are assumed. -/
theorem v2385_mixed_correlation (f g : G → ℂ) :
    (∫ x, ∫ c, f x * star (g (x+c)) ∂μ ∂μ) =
      (∫ x, f x ∂μ) * star (∫ y, g y ∂μ) := by
  have ht (x : G) : (∫ c, star (g (x+c)) ∂μ) = star (∫ y, g y ∂μ) := by
    calc
      _ = ∫ c, star (g c) ∂μ := by
        simpa only using (integral_add_left_eq_self (μ:=μ) (f:=fun y => star (g y)) x)
      _ = _ := by exact integral_conj
  simp_rw [integral_const_mul, ht, integral_mul_const]

/-- Same mixed cube in the order (a,b),x,c. -/
def v2385Mixed (F : V2383Vertex → G → ℂ) : ℂ :=
  ∫ p : G × G, ∫ x, ∫ c, v2385Raw F (x,p.1,p.2,c) ∂μ ∂μ ∂(μ.prod μ)

def v2385Average (F : V2383Vertex → G → ℂ) (j : Fin 2) (p : G × G) : ℂ :=
  ∫ x, v2385Half F j p x ∂μ

theorem v2385_mixed_pair (F : V2383Vertex → G → ℂ) :
    v2385Mixed μ F = ∫ p, v2385Average μ F 0 p * star (v2385Average μ F 1 p) ∂(μ.prod μ) := by
  unfold v2385Mixed v2385Average
  simp_rw [v2385_mixed_face, v2385_mixed_correlation μ]

theorem v2385_half_reflect (F : V2383Vertex → G → ℂ) (j k : Fin 2) (p : G × G) (x : G) :
    v2385Half (v2383Reflect 2 j F) k p x = v2385Half F j p x := by
  have h (a b : Fin 2) : (fun i : Fin 3 => if i=2 then j else (![a,b,k] : V2383Vertex) i) = ![a,b,j] := by
    funext i
    fin_cases i <;> simp
  unfold v2385Half v2383Reflect
  simp only [h]

theorem v2385_reflected_energy (F : V2383Vertex → G → ℂ) (j : Fin 2) :
    v2385Mixed μ (v2383Reflect 2 j F) =
      ((∫ p, ‖v2385Average μ F j p‖^2 ∂(μ.prod μ) : ℝ) : ℂ) := by
  rw [v2385_mixed_pair]
  simp only [v2385Average, v2385_half_reflect]
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [Complex.sq_norm]
  exact Complex.mul_conj _

theorem v2385_half_measurable (F : V2383Vertex → G → ℂ) (j : Fin 2)
    (hf : ∀ i, Measurable (F i)) :
    Measurable (fun z : (G × G) × G => v2385Half F j z.1 z.2) := by
  unfold v2385Half
  fun_prop

theorem v2385_half_bound (F : V2383Vertex → G → ℂ) (j : Fin 2)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (p : G × G) (x : G) : ‖v2385Half F j p x‖ ≤ 1 := by
  simp only [v2385Half, norm_mul, norm_star]
  calc
    _ ≤ (1:ℝ)*1*1*1 := by gcongr <;> exact hF _ _
    _ = 1 := by ring

theorem v2385_average_measurable (F : V2383Vertex → G → ℂ) (j : Fin 2)
    (hf : ∀ i, Measurable (F i)) : Measurable (v2385Average μ F j) := by
  exact (v2385_half_measurable F j hf).stronglyMeasurable.integral_prod_right'.measurable

theorem v2385_average_bound (F : V2383Vertex → G → ℂ) (j : Fin 2)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (p : G × G) : ‖v2385Average μ F j p‖ ≤ 1 := by
  unfold v2385Average
  simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (Filter.Eventually.of_forall (fun x => v2385_half_bound F j hF p x)))

/-- Actual last-axis continuous reflection for bounded measurable inputs.
The integrability of the two section energies follows from probability
normalization and the uniform bounds, rather than being assumed. -/
theorem v2385_last_reflection (F : V2383Vertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    ‖v2385Mixed μ F‖^2 ≤
      ‖v2385Mixed μ (v2383Reflect 2 0 F)‖ * ‖v2385Mixed μ (v2383Reflect 2 1 F)‖ := by
  let ν := μ.prod μ
  let u := v2385Average μ F 0
  let v := v2385Average μ F 1
  have hu : Measurable u := v2385_average_measurable μ F 0 hf
  have hv : Measurable v := v2385_average_measurable μ F 1 hf
  have hb (j : Fin 2) (p : G × G) := v2385_average_bound μ F j hF p
  have hU : Integrable (fun p => ‖u p‖^2) ν := by
    apply Integrable.of_bound (C:=1) (by fun_prop)
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa [u] using (pow_le_pow_left₀ (norm_nonneg _) (hb 0 p) 2)
  have hV : Integrable (fun p => ‖v p‖^2) ν := by
    apply Integrable.of_bound (C:=1) (by fun_prop)
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa [v] using (pow_le_pow_left₀ (norm_nonneg _) (hb 1 p) 2)
  have hUV : Integrable (fun p => ‖u p‖ * ‖v p‖) ν := by
    apply Integrable.of_bound (C:=1) (by fun_prop)
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    simpa [u,v] using (mul_le_mul (hb 0 p) (hb 1 p) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1))
  have h := v2383_complex_integral_cs ν u v hU hV hUV
  rw [v2385_mixed_pair, v2385_reflected_energy, v2385_reflected_energy]
  simp only [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact h

/-- Identification of the diagonal of the mixed functional, without any
new Haar identity. The reflected energy is genuinely nonnegative. -/
theorem v2385_diagonal_energy (f : G → ℂ) :
    v2385Mixed μ (fun _ => f) =
      ((∫ p, ‖v2385Average μ (fun _ => f) 0 p‖^2 ∂(μ.prod μ) : ℝ) : ℂ) := by
  have h : v2383Reflect 2 0 (fun _ : V2383Vertex => f) = (fun _ => f) := rfl
  simpa only [h] using v2385_reflected_energy μ (fun _ => f) 0

/-- Fubini connects the reflected four-variable functional with the actual
iterated cube used in V238.3, rather than assuming a diagonal bridge. -/
theorem v2385_iterated_mixed (F : V2383Vertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    v2385Mixed μ F = ∫ a, ∫ b, ∫ x, ∫ c, v2385Raw F (x,a,b,c) ∂μ ∂μ ∂μ ∂μ := by
  rw [v2385_mixed_pair]
  simp_rw [v2385_mixed_face, v2385_mixed_correlation μ]
  have h0 := v2385_average_measurable μ F 0 hf
  have h1 := v2385_average_measurable μ F 1 hf
  have hm : Measurable (fun p => v2385Average μ F 0 p * star (v2385Average μ F 1 p)) := by
    fun_prop
  have hi : Integrable (fun p => v2385Average μ F 0 p * star (v2385Average μ F 1 p)) (μ.prod μ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [] with p
    rw [norm_mul,norm_star]
    simpa using mul_le_mul (v2385_average_bound μ F 0 hF p)
      (v2385_average_bound μ F 1 hF p) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  exact integral_prod _ hi

theorem v2385_diagonal_identification (f : G → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    v2385Mixed μ (fun _ => f) = v2383IteratedCube μ f := by
  rw [v2385_iterated_mixed μ _ (fun _ => hf) (fun _ => hb)]
  rfl

end MixedHaar

/-- A positive indicator cube region gives a positive denominator. This
abstract measure statement isolates the remaining concrete T16 box measure. -/
theorem v2387_positive_indicator_region {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (A : Set X) (hA : MeasurableSet A)
    (f : X → ℝ) (hf : Integrable f ν) (hn : ∀ x, 0 ≤ f x)
    (h1 : ∀ x ∈ A, 1 ≤ f x) (hpos : 0 < (ν A).toReal) :
    0 < ∫ x, f x ∂ν := by
  have hle : ∀ x, A.indicator (fun _ : X => (1:ℝ)) x ≤ f x := by
    intro x
    by_cases hx : x ∈ A
    · simpa [Set.indicator_of_mem hx] using h1 x hx
    · simpa [Set.indicator_of_notMem hx] using hn x
  have he : (∫ x in A, (1:ℝ) ∂ν) = (ν A).toReal := by simp [Measure.real]
  have hj := integral_mono ((integrable_const (1:ℝ)).indicator hA) hf hle
  rw [integral_indicator hA, he] at hj
  exact hpos.trans_le hj

/-- An explicit positive-volume box of supported real cube vertices. -/
theorem v2387_positive_box (x a b c : ℝ) (hx : 0 ≤ x ∧ x ≤ 1/4)
    (ha : 0 ≤ a ∧ a ≤ 1/8) (hb : 0 ≤ b ∧ b ≤ 1/8) (hc : 0 ≤ c ∧ c ≤ 1/8)
    (ω : V2383Vertex) : 0 ≤ v2382Vertex ω (x,a,b,c) ∧ v2382Vertex ω (x,a,b,c) < 1 := by
  unfold v2382Vertex
  split_ifs <;> constructor <;> linarith [hx.1,hx.2,ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

end
end OpenAI086

#print axioms OpenAI086.v2385_mixed_face
#print axioms OpenAI086.v2385_mixed_correlation
#print axioms OpenAI086.v2385_mixed_pair
#print axioms OpenAI086.v2385_half_reflect
#print axioms OpenAI086.v2385_reflected_energy
#print axioms OpenAI086.v2385_half_measurable
#print axioms OpenAI086.v2385_half_bound
#print axioms OpenAI086.v2385_average_measurable
#print axioms OpenAI086.v2385_average_bound
#print axioms OpenAI086.v2385_last_reflection
#print axioms OpenAI086.v2385_diagonal_energy
#print axioms OpenAI086.v2387_positive_indicator_region
#print axioms OpenAI086.v2387_positive_box

#print axioms OpenAI086.v2385_iterated_mixed
#print axioms OpenAI086.v2385_diagonal_identification

/-! V238.8–9: cyclic invariance of the common product-Haar cube, all
three reflections, and the mixed eighth-power estimate. These are source
candidates pending the pinned Lean build. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
noncomputable section

section CyclicHaar
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- Bounded measurable functions on a probability space are integrable. -/
theorem v2388_bounded_integrable {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : X → ℂ)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) : Integrable f ν := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall hb

/-- Uniform boundedness of parameter integrals, including every section. -/
theorem v2388_section_bound {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (f : X → Y → ℂ)
    (hb : ∀ x y, ‖f x y‖ ≤ 1) (x : X) : ‖∫ y, f x y ∂ν‖ ≤ 1 := by
  exact norm_integral_le_of_norm_le_const (μ:=ν) (Filter.Eventually.of_forall (hb x))

/-- Fubini for a jointly measurable bounded kernel. -/
theorem v2388_fubini {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (f : X × Y → ℂ) (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    (∫ z, f z ∂(ν.prod ρ)) = ∫ x, ∫ y, f (x,y) ∂ρ ∂ν := by
  exact integral_prod f (v2388_bounded_integrable (ν.prod ρ) f hf hb)

/-- Fubini swap, with integrability supplied by the boundedness hypotheses. -/
theorem v2388_swap_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (f : X × Y → ℂ) (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    (∫ x, ∫ y, f (x,y) ∂ρ ∂ν) = ∫ y, ∫ x, f (x,y) ∂ν ∂ρ := by
  exact integral_integral_swap (f:=fun x y => f (x,y))
    (v2388_bounded_integrable (ν.prod ρ) f hf hb)

/-- Actual common cube integral with the manuscript's order of coordinates. -/
def v2388Product (F : V2383Vertex → G → ℂ) : ℂ :=
  ∫ z, v2385Raw F z ∂v2381CubeMeasure μ

theorem v2388_raw_measurable (F : V2383Vertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) : Measurable (v2385Raw F) := by
  have h0 := v2385_half_measurable F 0 hf
  have h1 := v2385_half_measurable F 1 hf
  have h : v2385Raw F = fun z : G × G × G × G =>
      v2385Half F 0 (z.2.1,z.2.2.1) z.1 *
        star (v2385Half F 1 (z.2.1,z.2.2.1) (z.1+z.2.2.2)) := by
    funext z
    rcases z with ⟨x,a,b,c⟩
    exact v2385_mixed_face F x a b c
  rw [h]
  exact (h0.comp (by fun_prop : Measurable (fun z : G × G × G × G =>
    ((z.2.1,z.2.2.1),z.1)))).mul
    ((h1.comp (by fun_prop : Measurable (fun z : G × G × G × G =>
      ((z.2.1,z.2.2.1),z.1+z.2.2.2)))).star)

theorem v2388_raw_bound (F : V2383Vertex → G → ℂ)
    (hb : ∀ i x, ‖F i x‖ ≤ 1) (z : G × G × G × G) : ‖v2385Raw F z‖ ≤ 1 := by
  rcases z with ⟨x,a,b,c⟩
  rw [v2385_mixed_face, norm_mul, norm_star]
  simpa using mul_le_mul (v2385_half_bound F 0 hb (a,b) x)
    (v2385_half_bound F 1 hb (a,b) (x+c)) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

/-- A Fubini bridge between the common product measure and the actual
last-axis mixed functional. All kernels here are bounded and measurable. -/
theorem v2388_product_eq_mixed (F : V2383Vertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) :
    v2388Product μ F = v2385Mixed μ F := by
  let H : G × (G × G) → G → ℂ := fun p c => v2385Raw F (p.1,p.2.1,p.2.2,c)
  have hH : Measurable (Function.uncurry H) :=
    (v2388_raw_measurable F hf).comp (by unfold H Function.uncurry; fun_prop)
  let K : G × (G × G) → ℂ := fun p => ∫ c, H p c ∂μ
  have hK : Measurable K := hH.stronglyMeasurable.integral_prod_right'.measurable
  have hk (p : G × (G × G)) : ‖K p‖ ≤ 1 :=
    v2388_section_bound μ H (fun p c => v2388_raw_bound F hb (p.1,p.2.1,p.2.2,c)) p
  have hx (x : G) : (∫ z : G × G × G, v2385Raw F (x,z.1,z.2.1,z.2.2)
      ∂(μ.prod (μ.prod μ))) = ∫ a, ∫ b, K (x,a,b) ∂μ ∂μ := by
    rw [v2388_fubini μ (μ.prod μ) _
      ((v2388_raw_measurable F hf).comp (by fun_prop)) (fun z => v2388_raw_bound F hb _)]
    apply integral_congr_ae
    filter_upwards [] with a
    exact v2388_fubini μ μ _ ((v2388_raw_measurable F hf).comp (by fun_prop))
      (fun z => v2388_raw_bound F hb _)
  unfold v2388Product v2381CubeMeasure
  rw [v2388_fubini μ (μ.prod (μ.prod μ)) _ (v2388_raw_measurable F hf) (v2388_raw_bound F hb)]
  simp_rw [hx]
  have hp (x : G) : (∫ a, ∫ b, K (x,a,b) ∂μ ∂μ) = ∫ p, K (x,p) ∂(μ.prod μ) :=
    (v2388_fubini μ μ _ (hK.comp (by fun_prop)) (fun p => hk (x,p))).symm
  simp_rw [hp]
  rw [v2388_swap_integral μ (μ.prod μ) K hK hk] <;> rfl

/-- Cycle the three increments without altering the base point. -/
def v2388Rotate {X : Type*} (z : X × X × X × X) : X × X × X × X :=
  (z.1,z.2.2.1,z.2.2.2,z.2.1)

def v2388RotateFamily {A : Type*} (F : V2383Vertex → A) : V2383Vertex → A :=
  fun ω => F ![ω 1,ω 2,ω 0]

theorem v2388_rotation_measure : MeasurePreserving (v2388Rotate (X:=G))
    (v2381CubeMeasure μ) (v2381CubeMeasure μ) := by
  have h := (measurePreserving_prodAssoc μ μ μ).comp
    (Measure.measurePreserving_swap (μ:=μ) (ν:=μ.prod μ))
  simpa [v2388Rotate,v2381CubeMeasure,Prod.map,Function.comp_def] using
    (MeasurePreserving.id μ).prod h

/-- The cyclic relabeling preserves parity and the full eight-factor product. -/
theorem v2388_raw_rotate (F : V2383Vertex → G → ℂ) (z : G × G × G × G) :
    v2385Raw (v2388RotateFamily F) z = v2385Raw F (v2388Rotate z) := by
  rcases z with ⟨x,a,b,c⟩
  have hu : (Finset.univ : Finset V2383Vertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  unfold v2385Raw
  rw [hu]
  simp (disch := decide) [Finset.prod_insert, Fin.sum_univ_three, v2382Vertex,
    v2388RotateFamily, v2388Rotate, add_assoc, add_comm, add_left_comm] <;> ring

theorem v2388_mixed_rotate (F : V2383Vertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) :
    v2385Mixed μ (v2388RotateFamily F) = v2385Mixed μ F := by
  rw [← v2388_product_eq_mixed μ F hf hb,
    ← v2388_product_eq_mixed μ (v2388RotateFamily F) (fun i => hf _) (fun i x => hb _ x)]
  unfold v2388Product
  simp_rw [v2388_raw_rotate]
  have h := integral_map_of_stronglyMeasurable (v2388_rotation_measure μ).measurable
    (v2388_raw_measurable F hf).stronglyMeasurable
  rw [(v2388_rotation_measure μ).map_eq] at h
  exact h.symm

/-- Rotation transports reflections from axes 0 and 1 to 1 and 2. -/
theorem v2388_rotate_reflect0 {A : Type*} (F : V2383Vertex → A) (b : Fin 2) :
    v2388RotateFamily (v2383Reflect 0 b F) = v2383Reflect 1 b (v2388RotateFamily F) := by
  funext ω
  unfold v2388RotateFamily v2383Reflect
  congr 1
  funext j
  fin_cases j <;> simp

theorem v2388_rotate_reflect1 {A : Type*} (F : V2383Vertex → A) (b : Fin 2) :
    v2388RotateFamily (v2383Reflect 1 b F) = v2383Reflect 2 b (v2388RotateFamily F) := by
  funext ω
  unfold v2388RotateFamily v2383Reflect
  congr 1
  funext j
  fin_cases j <;> simp

/-- All three genuine mixed cube reflections, with no reflection premise. -/
theorem v2388_all_reflections (F : V2383Vertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) (j : Fin 3) :
    ‖v2385Mixed μ F‖^2 ≤
      ‖v2385Mixed μ (v2383Reflect j 0 F)‖ * ‖v2385Mixed μ (v2383Reflect j 1 F)‖ := by
  have rot (A : V2383Vertex → G → ℂ) (ha : ∀ i, Measurable (A i))
      (hA : ∀ i x, ‖A i x‖ ≤ 1) := v2388_mixed_rotate μ A ha hA
  have h1 (A : V2383Vertex → G → ℂ) (ha : ∀ i, Measurable (A i))
      (hA : ∀ i x, ‖A i x‖ ≤ 1) : ‖v2385Mixed μ A‖^2 ≤
        ‖v2385Mixed μ (v2383Reflect 1 0 A)‖ * ‖v2385Mixed μ (v2383Reflect 1 1 A)‖ := by
    have h := v2385_last_reflection μ (v2388RotateFamily A) (fun i => ha _) (fun i x => hA _ x)
    rw [rot A ha hA, ← v2388_rotate_reflect1, ← v2388_rotate_reflect1] at h
    rw [rot (v2383Reflect 1 0 A) (fun i => ha _) (fun i x => hA _ x),
      rot (v2383Reflect 1 1 A) (fun i => ha _) (fun i x => hA _ x)] at h
    exact h
  fin_cases j
  · have h := h1 (v2388RotateFamily F) (fun i => hf _) (fun i x => hb _ x)
    rw [rot F hf hb, ← v2388_rotate_reflect0, ← v2388_rotate_reflect0] at h
    rw [rot (v2383Reflect 0 0 F) (fun i => hf _) (fun i x => hb _ x),
      rot (v2383Reflect 0 1 F) (fun i => hf _) (fun i x => hb _ x)] at h
    exact h
  · exact h1 F hf hb
  · exact v2385_last_reflection μ F hf hb

/-- Genuine mixed Gowers inequality in eighth-power form for bounded
measurable inputs; the combinatorial iteration is on a closed subtype,
not on arbitrary functions satisfying a global reflection assumption. -/
theorem v2388_gcs_power (F : V2383Vertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) :
    ‖v2385Mixed μ F‖^8 ≤ ∏ ω : V2383Vertex, ‖v2385Mixed μ (fun _ => F ω)‖ := by
  let A := { f : G → ℂ // Measurable f ∧ ∀ x, ‖f x‖ ≤ 1 }
  let B : V2383Vertex → A := fun i => ⟨F i,hf i,hb i⟩
  let L : (V2383Vertex → A) → ℝ := fun E => ‖v2385Mixed μ (fun i => (E i).val)‖
  have hr (E : V2383Vertex → A) (j : Fin 3) : L E ^ 2 ≤
      L (v2383Reflect j 0 E) * L (v2383Reflect j 1 E) :=
    v2388_all_reflections μ (fun i => (E i).val) (fun i => (E i).property.1)
      (fun i => (E i).property.2) j
  exact v2383_reflection_iteration L (fun E => norm_nonneg _) hr B

/-- The U3 quantity on bounded measurable inputs, with a nonnegative
real eighth root. Its diagonal energy is the manuscript's raw cube. -/
def v2389U (f : G → ℂ) : ℝ := ‖v2385Mixed μ (fun _ => f)‖ ^ (1/8 : ℝ)

theorem v2389_U_nonneg (f : G → ℂ) : 0 ≤ v2389U μ f := by
  exact Real.rpow_nonneg (norm_nonneg _) _

theorem v2389_U_power (f : G → ℂ) : v2389U μ f ^ 8 = ‖v2385Mixed μ (fun _ => f)‖ := by
  unfold v2389U
  rw [← Real.rpow_mul_natCast (norm_nonneg (v2385Mixed μ (fun _ => f)))]
  norm_num

theorem v2389_gcs (F : V2383Vertex → G → ℂ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ 1) :
    ‖v2385Mixed μ F‖ ≤ ∏ ω : V2383Vertex, v2389U μ (F ω) := by
  apply v2383_gcs_root _ _ (norm_nonneg _) (fun i => v2389_U_nonneg μ (F i))
  simpa only [v2389_U_power] using v2388_gcs_power μ F hf hb

/-- For bounded measurable functions the eighth power equals the actual
product-Haar cube, with no absolute value or real-part ambiguity. -/
theorem v2389_cube_power (f : G → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    v2388Product μ (fun _ => f) = (((v2389U μ f)^8 : ℝ) : ℂ) := by
  rw [v2388_product_eq_mixed μ _ (fun _ => hf) (fun _ => hb), v2389_U_power,
    v2385_diagonal_energy μ f]
  have hn : 0 ≤ ∫ p, ‖v2385Average μ (fun _ => f) 0 p‖^2 ∂(μ.prod μ) :=
    integral_nonneg (fun _ => sq_nonneg _)
  simp [Complex.norm_real, Real.norm_of_nonneg hn]

end CyclicHaar
end
end OpenAI086

#print axioms OpenAI086.v2388_bounded_integrable
#print axioms OpenAI086.v2388_section_bound
#print axioms OpenAI086.v2388_fubini
#print axioms OpenAI086.v2388_swap_integral
#print axioms OpenAI086.v2388_raw_measurable
#print axioms OpenAI086.v2388_raw_bound
#print axioms OpenAI086.v2388_product_eq_mixed
#print axioms OpenAI086.v2388_rotation_measure
#print axioms OpenAI086.v2388_raw_rotate
#print axioms OpenAI086.v2388_mixed_rotate
#print axioms OpenAI086.v2388_rotate_reflect0
#print axioms OpenAI086.v2388_rotate_reflect1
#print axioms OpenAI086.v2388_all_reflections
#print axioms OpenAI086.v2388_gcs_power
#print axioms OpenAI086.v2389_U_nonneg
#print axioms OpenAI086.v2389_U_power
#print axioms OpenAI086.v2389_gcs
#print axioms OpenAI086.v2389_cube_power

/-! V238.10–11. Bounded seminorm and the actual L2 integrand.
All declarations below are candidates pending compilation. Use the product
Haar functional so the same definition can later accept unbounded L2 inputs. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
section Seminorm
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

def v23810U (f : G → ℂ) : ℝ := ‖v2388Product μ (fun _ => f)‖ ^ (1/8 : ℝ)

theorem v23810_U_nonneg (f : G → ℂ) : 0 ≤ v23810U μ f :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem v23810_U_power (f : G → ℂ) : v23810U μ f ^ 8 = ‖v2388Product μ (fun _ => f)‖ := by
  unfold v23810U
  rw [← Real.rpow_mul_natCast (norm_nonneg (v2388Product μ (fun _ => f)))]
  norm_num

theorem v23810_U_unit (f : G → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    v23810U μ f = v2389U μ f := by
  unfold v23810U v2389U
  rw [v2388_product_eq_mixed μ _ (fun _ => hf) (fun _ => hb)]

/-- Four even and four odd vertices give the same scalar multiplier for
all mixed families. This identity is pointwise, without integrability. -/
theorem v23810_raw_scale (c : ℂ) (F : V2383Vertex → G → ℂ) (z : G × G × G × G) :
    v2385Raw (fun i x => c * F i x) z = (c^4 * (star c)^4) * v2385Raw F z := by
  have hu : (Finset.univ : Finset V2383Vertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  unfold v2385Raw
  rw [hu]
  simp (disch := decide) [Finset.prod_insert, Fin.sum_univ_three, star_mul] <;> ring

theorem v23810_product_scale (c : ℂ) (F : V2383Vertex → G → ℂ) :
    v2388Product μ (fun i x => c * F i x) = (c^4 * (star c)^4) * v2388Product μ F := by
  unfold v2388Product
  simp_rw [v23810_raw_scale]
  rw [integral_const_mul]

theorem v23810_product_scale_norm (c : ℂ) (F : V2383Vertex → G → ℂ) :
    ‖v2388Product μ (fun i x => c * F i x)‖ = ‖c‖^8 * ‖v2388Product μ F‖ := by
  rw [v23810_product_scale μ, norm_mul, norm_mul, norm_pow, norm_pow, norm_star]
  ring

/-- Equality of nonnegative eighth powers determines the base, even at zero. -/
theorem v23810_pow_injective (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^8 = b^8) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have hs : a^8 < b^8 := by gcongr
    linarith
  · exact hab
  · have hs : b^8 < a^8 := by gcongr
    linarith

theorem v23810_U_scale (c : ℂ) (f : G → ℂ) :
    v23810U μ (fun x => c * f x) = ‖c‖ * v23810U μ f := by
  apply v23810_pow_injective _ _ (v23810_U_nonneg μ _) (mul_nonneg (norm_nonneg _) (v23810_U_nonneg μ _))
  rw [v23810_U_power, mul_pow, v23810_U_power]
  exact v23810_product_scale_norm μ c (fun _ => f)

theorem v23810_U_zero : v23810U μ (fun _ : G => 0) = 0 := by
  simpa using v23810_U_scale μ (0:ℂ) (fun _ : G => 1)

/-- The mixed inequality in the actual product-Haar convention for
arbitrary common finite bounds, by normalization, not a stronger premise. -/
theorem v23810_gcs_bounded (F : V2383Vertex → G → ℂ) (M : ℝ) (hM : 0 < M)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ M) :
    ‖v2388Product μ F‖ ≤ ∏ i, v23810U μ (F i) := by
  let E : V2383Vertex → G → ℂ := fun i x => (M:ℂ)⁻¹ * F i x
  have hMc : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hE : ∀ i, Measurable (E i) := by intro i; unfold E; fun_prop
  have hEb : ∀ i x, ‖E i x‖ ≤ 1 := by
    intro i x
    simp only [E, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    calc
      M⁻¹ * ‖F i x‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hb i x) (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hEF : F = fun i x => (M:ℂ) * E i x := by
    funext i x
    simp [E, ← mul_assoc, hMc]
  have h := v2389_gcs μ E hE hEb
  rw [← v2388_product_eq_mixed μ E hE hEb] at h
  have hU (i : V2383Vertex) : v2389U μ (E i) = v23810U μ (E i) :=
    (v23810_U_unit μ (E i) (hE i) (hEb i)).symm
  simp_rw [hU] at h
  calc
    ‖v2388Product μ F‖ = M^8 * ‖v2388Product μ E‖ := by
      rw [hEF, v23810_product_scale_norm μ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    _ ≤ M^8 * ∏ i, v23810U μ (E i) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ∏ i, v23810U μ (F i) := by
      simp_rw [hEF, v23810_U_scale μ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
      rw [Finset.prod_mul_distrib]
      simp [Fintype.card_fun]

/-- Every choice picks exactly one of the two functions at each vertex. -/
def v23810Choice (f g : G → ℂ) (s : V2383Vertex → Fin 2) : V2383Vertex → G → ℂ :=
  fun i => if s i = 0 then f else g

theorem v23810_raw_add (f g : G → ℂ) (z : G × G × G × G) :
    v2385Raw (fun _ x => f x + g x) z = ∑ s : V2383Vertex → Fin 2, v2385Raw (v23810Choice f g s) z := by
  classical
  let A (i : V2383Vertex) (j : Fin 2) :=
    if (∑ k : Fin 3, (i k).val) % 2 = 0 then (if j = 0 then f else g) (v2382Vertex i z)
    else star ((if j = 0 then f else g) (v2382Vertex i z))
  have h (i : V2383Vertex) :
      (if (∑ k : Fin 3, (i k).val) % 2 = 0 then f (v2382Vertex i z) + g (v2382Vertex i z)
        else star (f (v2382Vertex i z) + g (v2382Vertex i z))) = ∑ j : Fin 2, A i j := by
    simp [A, Fin.sum_univ_two, star_add]
    split_ifs <;> rfl
  unfold v2385Raw
  simp_rw [h]
  rw [Fintype.prod_sum A]
  rfl

theorem v23810_raw_integrable (F : V2383Vertex → G → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ M) :
    Integrable (v2385Raw F) (v2381CubeMeasure μ) := by
  apply Integrable.of_bound (v2388_raw_measurable F hf).aestronglyMeasurable (M^8)
  apply Filter.Eventually.of_forall
  intro z
  unfold v2385Raw
  rw [norm_prod]
  calc
    _ ≤ ∏ _i : V2383Vertex, M := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i hi
      split_ifs <;> simpa using hb i (v2382Vertex i z)
    _ = M^8 := by simp [Fintype.card_fun]

theorem v23810_product_add (f g : G → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hf : Measurable f) (hg : Measurable g) (hfb : ∀ x, ‖f x‖ ≤ M) (hgb : ∀ x, ‖g x‖ ≤ M) :
    v2388Product μ (fun _ x => f x + g x) =
      ∑ s : V2383Vertex → Fin 2, v2388Product μ (v23810Choice f g s) := by
  unfold v2388Product
  simp_rw [v23810_raw_add]
  rw [integral_finset_sum _ (fun s _ => v23810_raw_integrable μ _ M hM
    (by intro i; unfold v23810Choice; split_ifs <;> assumption)
    (by intro i x; unfold v23810Choice; split_ifs <;> first | exact hfb x | exact hgb x))]

/-- The 256 choices collect to the eighth power of the sum. -/
theorem v23810_choice_mass (a b : ℝ) :
    (∑ s : V2383Vertex → Fin 2, ∏ i, if s i = 0 then a else b) = (a+b)^8 := by
  rw [← Fintype.prod_sum (fun (_i : V2383Vertex) (j : Fin 2) => if j = 0 then a else b)]
  simp [Fin.sum_univ_two, Fintype.card_fun]

/-- Triangle inequality for arbitrary bounded measurable functions. -/
theorem v23810_U_triangle (f g : G → ℂ) (M : ℝ) (hM : 0 < M)
    (hf : Measurable f) (hg : Measurable g) (hfb : ∀ x, ‖f x‖ ≤ M) (hgb : ∀ x, ‖g x‖ ≤ M) :
    v23810U μ (fun x => f x + g x) ≤ v23810U μ f + v23810U μ g := by
  have h (s : V2383Vertex → Fin 2) := v23810_gcs_bounded μ (v23810Choice f g s) M hM
    (by intro i; unfold v23810Choice; split_ifs <;> assumption)
    (by intro i x; unfold v23810Choice; split_ifs <;> first | exact hfb x | exact hgb x)
  have hpow : v23810U μ (fun x => f x + g x)^8 ≤ (v23810U μ f + v23810U μ g)^8 := by
    rw [v23810_U_power, v23810_product_add μ f g M hM.le hf hg hfb hgb]
    calc
      _ ≤ ∑ s : V2383Vertex → Fin 2, ‖v2388Product μ (v23810Choice f g s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : V2383Vertex → Fin 2, ∏ i, v23810U μ (v23810Choice f g s i) :=
        Finset.sum_le_sum (fun s _ => h s)
      _ = _ := by
        have he (s : V2383Vertex → Fin 2) (i : V2383Vertex) :
            v23810U μ (v23810Choice f g s i) =
              (if s i = 0 then v23810U μ f else v23810U μ g) := by
          unfold v23810Choice
          split_ifs <;> rfl
        simp_rw [he]
        exact v23810_choice_mass _ _
  by_contra! hbad
  have hstrict : (v23810U μ f + v23810U μ g)^8 < v23810U μ (fun x => f x + g x)^8 := by
    have hn := add_nonneg (v23810_U_nonneg μ f) (v23810_U_nonneg μ g)
    gcongr
  exact (not_lt_of_ge hpow) hstrict

end Seminorm
end
end OpenAI086

#print axioms OpenAI086.v23810_U_nonneg
#print axioms OpenAI086.v23810_U_power
#print axioms OpenAI086.v23810_U_unit
#print axioms OpenAI086.v23810_raw_scale
#print axioms OpenAI086.v23810_product_scale
#print axioms OpenAI086.v23810_product_scale_norm
#print axioms OpenAI086.v23810_pow_injective
#print axioms OpenAI086.v23810_U_scale
#print axioms OpenAI086.v23810_U_zero
#print axioms OpenAI086.v23810_gcs_bounded
#print axioms OpenAI086.v23810_raw_add
#print axioms OpenAI086.v23810_raw_integrable
#print axioms OpenAI086.v23810_product_add
#print axioms OpenAI086.v23810_choice_mass
#print axioms OpenAI086.v23810_U_triangle

namespace OpenAI086
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
section CubeL2
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

def v23811Low : Fin 4 → V2383Vertex := ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1]]
def v23811High : Fin 4 → V2383Vertex := ![![1,1,1], ![0,1,1], ![1,0,1], ![1,1,0]]
def v23811Mass (f : G → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ^2 ∂μ

def v23811Budget (F : V2383Vertex → G → ℂ) : ℝ≥0∞ :=
    (v23811Mass μ (F ![0,0,0]) * (v23811Mass μ (F ![1,0,0]) *
      (v23811Mass μ (F ![0,1,0]) * v23811Mass μ (F ![0,0,1])))) ^ (1/2:ℝ) *
    (v23811Mass μ (F ![1,1,1]) * (v23811Mass μ (F ![0,1,1]) *
      (v23811Mass μ (F ![1,0,1]) * v23811Mass μ (F ![1,1,0])))) ^ (1/2:ℝ)

/-- Norm of the conjugated integrand, regrouped into the two tetrahedra. -/
theorem v23811_raw_tetrahedra (F : V2383Vertex → G → ℂ) (z : G × G × G × G) :
    ‖v2385Raw F z‖ₑ =
      (let y := v18CubeLow z
       ‖F ![0,0,0] y.1‖ₑ * (‖F ![1,0,0] y.2.1‖ₑ *
         (‖F ![0,1,0] y.2.2.1‖ₑ * ‖F ![0,0,1] y.2.2.2‖ₑ))) *
      (let y := v18CubeHigh z
       ‖F ![1,1,1] y.1‖ₑ * (‖F ![0,1,1] y.2.1‖ₑ *
         (‖F ![1,0,1] y.2.2.1‖ₑ * ‖F ![1,1,0] y.2.2.2‖ₑ))) := by
  rcases z with ⟨x,a,b,c⟩
  have hu : (Finset.univ : Finset V2383Vertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  unfold v2385Raw
  rw [hu]
  simp (disch := decide) [Finset.prod_insert, Fin.sum_univ_three, v2382Vertex,
    v18CubeLow, v18CubeHigh, enorm_mul, ← ofReal_norm, norm_star,
    add_assoc, add_comm, add_left_comm] <;> ac_rfl

/-- Genuine L2 mass bound for the original complex conjugated cube. -/
theorem v23811_raw_L2 (F : V2383Vertex → G → ℂ) (hf : ∀ i, Measurable (F i)) :
    (∫⁻ z, ‖v2385Raw F z‖ₑ ∂v2381CubeMeasure μ) ≤ v23811Budget μ F := by
  let A : Fin 4 → G → ℝ≥0∞ := fun i x => ‖F (v23811Low i) x‖ₑ
  let B : Fin 4 → G → ℝ≥0∞ := fun i x => ‖F (v23811High i) x‖ₑ
  have h := v2381_positive_cube_L2 μ A B (fun i => (hf _).enorm) (fun i => (hf _).enorm)
  simp [A, B, v23811Low, v23811High] at h
  simp only [v23811Budget, v23811Mass]
  simp_rw [v23811_raw_tetrahedra]
  exact h

/-- Finite square masses imply the actual mixed cube is Bochner integrable. -/
theorem v23811_raw_integrable (F : V2383Vertex → G → ℂ) (hf : ∀ i, Measurable (F i))
    (hfin : ∀ i, v23811Mass μ (F i) < ⊤) : Integrable (v2385Raw F) (v2381CubeMeasure μ) := by
  refine ⟨(v2388_raw_measurable F hf).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  apply (v23811_raw_L2 μ F hf).trans_lt
  unfold v23811Budget
  have h0 := hfin ![0,0,0]
  have h1 := hfin ![1,0,0]
  have h2 := hfin ![0,1,0]
  have h3 := hfin ![0,0,1]
  have h4 := hfin ![1,1,1]
  have h5 := hfin ![0,1,1]
  have h6 := hfin ![1,0,1]
  have h7 := hfin ![1,1,0]
  finiteness

theorem v23811_product_L2 (F : V2383Vertex → G → ℂ) (hf : ∀ i, Measurable (F i)) :
    ‖v2388Product μ F‖ₑ ≤ v23811Budget μ F := by
  unfold v2388Product
  exact (enorm_integral_le_lintegral_enorm (v2385Raw F)).trans (v23811_raw_L2 μ F hf)

end CubeL2
end
end OpenAI086

#print axioms OpenAI086.v23811_raw_tetrahedra
#print axioms OpenAI086.v23811_raw_L2
#print axioms OpenAI086.v23811_raw_integrable
#print axioms OpenAI086.v23811_product_L2

/-! V238.12: truncation by zero outside a norm ball. At each fixed cube
point the truncated product is either the original product or zero;
therefore the actual integrable untruncated product dominates it. -/
namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
section CubeTruncation
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

def v23812Trunc (n : ℕ) (f : G → ℂ) (x : G) : ℂ := if ‖f x‖ ≤ (n:ℝ) then f x else 0

theorem v23812_trunc_measurable (n : ℕ) (f : G → ℂ) (hf : Measurable f) :
    Measurable (v23812Trunc n f) := by
  unfold v23812Trunc
  exact hf.piecewise (measurableSet_le hf.norm measurable_const) measurable_const

theorem v23812_trunc_bound (n : ℕ) (f : G → ℂ) (x : G) :
    ‖v23812Trunc n f x‖ ≤ (n:ℝ) := by
  unfold v23812Trunc
  split_ifs <;> simp_all

theorem v23812_raw_trunc (n : ℕ) (F : V2383Vertex → G → ℂ) (z : G × G × G × G) :
    v2385Raw (fun i => v23812Trunc n (F i)) z =
      if ∀ i, ‖F i (v2382Vertex i z)‖ ≤ (n:ℝ) then v2385Raw F z else 0 := by
  classical
  by_cases h : ∀ i, ‖F i (v2382Vertex i z)‖ ≤ (n:ℝ)
  · rw [if_pos h]
    unfold v2385Raw
    apply Finset.prod_congr rfl
    intro i hi
    simp [v23812Trunc, h i]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    unfold v2385Raw
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [v23812Trunc, not_le.mpr hi]

theorem v23812_raw_trunc_dom (n : ℕ) (F : V2383Vertex → G → ℂ) (z : G × G × G × G) :
    ‖v2385Raw (fun i => v23812Trunc n (F i)) z‖ ≤ ‖v2385Raw F z‖ := by
  rw [v23812_raw_trunc]
  split_ifs <;> simp

theorem v23812_raw_eventually (F : V2383Vertex → G → ℂ) (z : G × G × G × G) :
    ∀ᶠ n : ℕ in atTop, v2385Raw (fun i => v23812Trunc n (F i)) z = v2385Raw F z := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i : V2383Vertex, ‖F i (v2382Vertex i z)‖ ≤ (n:ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨N, hN⟩ := exists_nat_gt ‖F i (v2382Vertex i z)‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hc : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    exact hN.le.trans hc
  filter_upwards [h] with n hn
  rw [v23812_raw_trunc, if_pos hn]

/-- Actual convergence of the mixed cube integral for L2 representatives,
using the integrability of the untruncated product established above. -/
theorem v23812_product_limit (F : V2383Vertex → G → ℂ) (hf : ∀ i, Measurable (F i))
    (hfin : ∀ i, v23811Mass μ (F i) < ⊤) :
    Tendsto (fun n : ℕ => v2388Product μ (fun i => v23812Trunc n (F i))) atTop
      (𝓝 (v2388Product μ F)) := by
  unfold v2388Product
  apply tendsto_integral_of_dominated_convergence (fun z => ‖v2385Raw F z‖)
  · intro n
    exact (v2388_raw_measurable _ (fun i => v23812_trunc_measurable n _ (hf i))).aestronglyMeasurable
  · exact (v23811_raw_integrable μ F hf hfin).norm
  · intro n
    exact Filter.Eventually.of_forall (v23812_raw_trunc_dom n F)
  · apply Filter.Eventually.of_forall
    intro z
    exact tendsto_const_nhds.congr' ((v23812_raw_eventually F z).mono (fun n h => h.symm))

theorem v23812_U_limit (f : G → ℂ) (hf : Measurable f) (hfin : v23811Mass μ f < ⊤) :
    Tendsto (fun n : ℕ => v23810U μ (v23812Trunc n f)) atTop (𝓝 (v23810U μ f)) := by
  have h := v23812_product_limit μ (fun _ => f) (fun _ => hf) (fun _ => hfin)
  have hc : Continuous (fun x : ℝ => x^(1/8:ℝ)) := Real.continuous_rpow_const (by norm_num)
  unfold v23810U
  exact hc.continuousAt.tendsto.comp (continuous_norm.continuousAt.tendsto.comp h)

/-- Mixed GCS extends to arbitrary measurable finite-square-mass inputs,
without assuming a limiting reflection identity or a bounded approximation theorem. -/
theorem v23812_gcs_L2 (F : V2383Vertex → G → ℂ) (hf : ∀ i, Measurable (F i))
    (hfin : ∀ i, v23811Mass μ (F i) < ⊤) :
    ‖v2388Product μ F‖ ≤ ∏ i, v23810U μ (F i) := by
  have hl := (continuous_norm.continuousAt.tendsto.comp (v23812_product_limit μ F hf hfin))
  have hr : Tendsto (fun n : ℕ => ∏ i, v23810U μ (v23812Trunc n (F i))) atTop
      (𝓝 (∏ i, v23810U μ (F i))) := by
    exact tendsto_finset_prod _ (fun i _ => v23812_U_limit μ (F i) (hf i) (hfin i))
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [] with n
  exact v23810_gcs_bounded μ (fun i => v23812Trunc n (F i)) ((n:ℝ)+1) (by positivity)
    (fun i => v23812_trunc_measurable n _ (hf i))
    (fun i x => (v23812_trunc_bound n _ x).trans (by linarith))

/-- Exact addition expansion is integrable for finite-square-mass choices,
so no separate domination argument for a sum of truncated inputs is needed. -/
theorem v23812_product_add_L2 (f g : G → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hff : v23811Mass μ f < ⊤) (hgg : v23811Mass μ g < ⊤) :
    v2388Product μ (fun _ x => f x + g x) =
      ∑ s : V2383Vertex → Fin 2, v2388Product μ (v23810Choice f g s) := by
  unfold v2388Product
  simp_rw [v23810_raw_add]
  rw [integral_finset_sum _ (fun s _ => v23811_raw_integrable μ _
    (by intro i; unfold v23810Choice; split_ifs <;> assumption)
    (by intro i; unfold v23810Choice; split_ifs <;> assumption))]

/-- Triangle inequality for measurable finite-square-mass functions. -/
theorem v23812_U_triangle_L2 (f g : G → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hff : v23811Mass μ f < ⊤) (hgg : v23811Mass μ g < ⊤) :
    v23810U μ (fun x => f x + g x) ≤ v23810U μ f + v23810U μ g := by
  have h (s : V2383Vertex → Fin 2) := v23812_gcs_L2 μ (v23810Choice f g s)
    (by intro i; unfold v23810Choice; split_ifs <;> assumption)
    (by intro i; unfold v23810Choice; split_ifs <;> assumption)
  have hp : v23810U μ (fun x => f x + g x)^8 ≤ (v23810U μ f + v23810U μ g)^8 := by
    rw [v23810_U_power, v23812_product_add_L2 μ f g hf hg hff hgg]
    calc
      _ ≤ ∑ s : V2383Vertex → Fin 2, ‖v2388Product μ (v23810Choice f g s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : V2383Vertex → Fin 2, ∏ i, v23810U μ (v23810Choice f g s i) :=
        Finset.sum_le_sum (fun s _ => h s)
      _ = _ := by
        have he (s : V2383Vertex → Fin 2) (i : V2383Vertex) :
            v23810U μ (v23810Choice f g s i) =
              (if s i = 0 then v23810U μ f else v23810U μ g) := by
          unfold v23810Choice
          split_ifs <;> rfl
        simp_rw [he]
        exact v23810_choice_mass _ _
  by_contra! hb
  have hstrict : (v23810U μ f + v23810U μ g)^8 < v23810U μ (fun x => f x + g x)^8 := by
    have hn := add_nonneg (v23810_U_nonneg μ f) (v23810_U_nonneg μ g)
    gcongr
  exact (not_lt_of_ge hp) hstrict

/-- The diagonal raw product is a nonnegative real even without a unit bound. -/
theorem v23812_cube_power_bounded (f : G → ℂ) (M : ℝ) (hM : 0 < M)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ M) :
    v2388Product μ (fun _ => f) = (((v23810U μ f)^8 : ℝ) : ℂ) := by
  let g : G → ℂ := fun x => (M:ℂ)⁻¹ * f x
  have hMc : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hg : Measurable g := by unfold g; fun_prop
  have hgb (x : G) : ‖g x‖ ≤ 1 := by
    simp only [g, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    calc
      M⁻¹ * ‖f x‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hb x) (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have he : f = fun x => (M:ℂ) * g x := by
    funext x
    simp [g, ← mul_assoc, hMc]
  have h := v2389_cube_power μ g hg hgb
  rw [← v23810_U_unit μ g hg hgb] at h
  calc
    v2388Product μ (fun _ => f) = ((M:ℂ)^4 * (star (M:ℂ))^4) * v2388Product μ (fun _ => g) := by
      rw [he, v23810_product_scale μ]
    _ = (((v23810U μ f)^8 : ℝ) : ℂ) := by
      rw [h, he, v23810_U_scale μ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
      push_cast
      simp [mul_pow] <;> ring

/-- Preserve the real nonnegative diagonal identity in the L2 limit. -/
theorem v23812_cube_power_L2 (f : G → ℂ) (hf : Measurable f) (hfin : v23811Mass μ f < ⊤) :
    v2388Product μ (fun _ => f) = (((v23810U μ f)^8 : ℝ) : ℂ) := by
  have hl := v23812_product_limit μ (fun _ => f) (fun _ => hf) (fun _ => hfin)
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((v23812_U_limit μ f hf hfin).pow 8)
  have he : (fun n : ℕ => v2388Product μ (fun _ => v23812Trunc n f)) =
      (fun n : ℕ => (((v23810U μ (v23812Trunc n f))^8 : ℝ) : ℂ)) := by
    funext n
    exact v23812_cube_power_bounded μ _ ((n:ℝ)+1) (by positivity)
      (v23812_trunc_measurable n f hf) (fun x => (v23812_trunc_bound n f x).trans (by linarith))
  rw [he] at hl
  exact tendsto_nhds_unique hl hr

end CubeTruncation
end
end OpenAI086

#print axioms OpenAI086.v23812_trunc_measurable
#print axioms OpenAI086.v23812_trunc_bound
#print axioms OpenAI086.v23812_raw_trunc
#print axioms OpenAI086.v23812_raw_trunc_dom
#print axioms OpenAI086.v23812_raw_eventually
#print axioms OpenAI086.v23812_product_limit
#print axioms OpenAI086.v23812_U_limit
#print axioms OpenAI086.v23812_gcs_L2
#print axioms OpenAI086.v23812_product_add_L2
#print axioms OpenAI086.v23812_U_triangle_L2

#print axioms OpenAI086.v23812_cube_power_bounded
#print axioms OpenAI086.v23812_cube_power_L2

/-! V238.13: almost-everywhere invariance and quantitative L2 continuity.
The vertex marginal maps already preserve Haar measure. No pointwise
measurability assumption is necessary in the final MemLp statements. -/
namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
section CubeContinuity
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

theorem v23813_raw_ae (F H : V2383Vertex → G → ℂ)
    (h : ∀ i, F i =ᵐ[μ] H i) :
    v2385Raw F =ᵐ[v2381CubeMeasure μ] v2385Raw H := by
  have hv (i : V2383Vertex) : (fun z => F i (v2382Vertex i z)) =ᵐ[v2381CubeMeasure μ]
      (fun z => H i (v2382Vertex i z)) :=
    (v2382_binary_vertex μ i).quasiMeasurePreserving.ae_eq_comp (h i)
  have ha : ∀ᵐ z ∂v2381CubeMeasure μ, ∀ i, F i (v2382Vertex i z) = H i (v2382Vertex i z) :=
    Filter.eventually_all.mpr hv
  filter_upwards [ha] with z hz
  unfold v2385Raw
  apply Finset.prod_congr rfl
  intro i _
  rw [hz i]

theorem v23813_product_ae (F H : V2383Vertex → G → ℂ) (h : ∀ i, F i =ᵐ[μ] H i) :
    v2388Product μ F = v2388Product μ H :=
  integral_congr_ae (v23813_raw_ae μ F H h)

theorem v23813_U_ae (f g : G → ℂ) (h : f =ᵐ[μ] g) : v23810U μ f = v23810U μ g := by
  unfold v23810U
  rw [v23813_product_ae μ _ _ (fun _ => h)]

/-- The square-mass formulation agrees with Mathlib's genuine L2 norm. -/
theorem v23813_mass_norm (f : G → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (v23811Mass μ f) ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf]
  norm_num [v23811Mass, ENNReal.rpow_two]

theorem v23813_mass_finite (f : G → ℂ) (hf : MemLp f 2 μ) : v23811Mass μ f < ⊤ := by
  have h := hf.eLpNorm_lt_top
  rw [v23813_mass_norm μ f hf.aestronglyMeasurable] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0:ℝ) < 1/2)).mp h

theorem v23813_budget_norm (F : V2383Vertex → G → ℂ) (hf : ∀ i, AEStronglyMeasurable (F i) μ) :
    v23811Budget μ F = ∏ i, eLpNorm (F i) 2 μ := by
  have hu : (Finset.univ : Finset V2383Vertex) =
      {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
       ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]} := by decide
  have he (i : V2383Vertex) := v23813_mass_norm μ (F i) (hf i)
  simp_rw [he]
  rw [hu]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton,
    v23811Budget, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)] <;> ac_rfl

/-- The original complex mixed cube bound with actual L2 norms, including
nonmeasurable representatives of a.e. strongly measurable functions. -/
theorem v23813_mixed_L2 (F : V2383Vertex → G → ℂ) (hf : ∀ i, MemLp (F i) 2 μ) :
    ‖v2388Product μ F‖ₑ ≤ ∏ i, eLpNorm (F i) 2 μ := by
  let H : V2383Vertex → G → ℂ := fun i => (hf i).aestronglyMeasurable.mk (F i)
  have hm (i : V2383Vertex) : Measurable (H i) :=
    (hf i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he (i : V2383Vertex) : F i =ᵐ[μ] H i := (hf i).aestronglyMeasurable.ae_eq_mk
  rw [v23813_product_ae μ F H he]
  have hb := v23811_product_L2 μ H hm
  rw [v23813_budget_norm μ H (fun i => (hm i).aestronglyMeasurable)] at hb
  have hn (i : V2383Vertex) : eLpNorm (F i) 2 μ = eLpNorm (H i) 2 μ := eLpNorm_congr_ae (he i)
  simpa only [← hn] using hb

def v23813L2 (f : G → ℂ) : ℝ := (eLpNorm f 2 μ).toReal

theorem v23813_real_mixed_L2 (F : V2383Vertex → G → ℂ) (hf : ∀ i, MemLp (F i) 2 μ) :
    ‖v2388Product μ F‖ ≤ ∏ i, v23813L2 μ (F i) := by
  have aux (s : Finset V2383Vertex) : (∏ i ∈ s, eLpNorm (F i) 2 μ) ≠ ⊤ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi]; exact ENNReal.mul_ne_top (hf i).eLpNorm_lt_top.ne ih
  have h := ENNReal.toReal_mono (aux Finset.univ) (v23813_mixed_L2 μ F hf)
  have hr (s : Finset V2383Vertex) : (∏ i ∈ s, eLpNorm (F i) 2 μ).toReal =
      ∏ i ∈ s, v23813L2 μ (F i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, ENNReal.toReal_mul, ih]; rfl
  rw [toReal_enorm, hr] at h
  exact h

theorem v23813_U_triangle_memLp (f g : G → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    v23810U μ (fun x => f x + g x) ≤ v23810U μ f + v23810U μ g := by
  let f' := hf.aestronglyMeasurable.mk f
  let g' := hg.aestronglyMeasurable.mk g
  have he : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have he' : g =ᵐ[μ] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hsum : (fun x => f x + g x) =ᵐ[μ] (fun x => f' x + g' x) := by
    filter_upwards [he, he'] with x hx hy
    rw [hx, hy]
  rw [v23813_U_ae μ _ _ hsum, v23813_U_ae μ f f' he, v23813_U_ae μ g g' he']
  exact v23812_U_triangle_L2 μ f' g' hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (v23813_mass_finite μ _ (hf.congr he)) (v23813_mass_finite μ _ (hg.congr he'))

theorem v23813_U_le_L2 (f : G → ℂ) (hf : MemLp f 2 μ) : v23810U μ f ≤ v23813L2 μ f := by
  have h := v23813_real_mixed_L2 μ (fun _ => f) (fun _ => hf)
  rw [← v23810_U_power] at h
  have hp : v23810U μ f ^ 8 ≤ v23813L2 μ f ^ 8 := by
    simpa [Finset.card_univ, Fintype.card_fun] using h
  by_contra! hh
  have hs : v23813L2 μ f ^ 8 < v23810U μ f ^ 8 := by
    have hn : 0 ≤ v23813L2 μ f := ENNReal.toReal_nonneg
    gcongr
  exact (not_lt_of_ge hp) hs

theorem v23813_U_sub_le (f g : G → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |v23810U μ f - v23810U μ g| ≤ v23813L2 μ (fun x => f x - g x) := by
  have hfg := v23813_U_triangle_memLp μ (fun x => f x - g x) g (hf.sub hg) hg
  have h1 : (fun x => (f x - g x) + g x) = f := by funext x; ring
  rw [h1] at hfg
  have h2 := v23813_U_triangle_memLp μ (fun x => g x - f x) f (hg.sub hf) hf
  have h3 : (fun x => (g x - f x) + f x) = g := by funext x; ring
  rw [h3] at h2
  have hneg : (fun x => g x - f x) = (fun x => (-1:ℂ) * (f x - g x)) := by funext x; ring
  rw [hneg, v23810_U_scale μ] at h2
  simp at h2
  have h := v23813_U_le_L2 μ _ (hf.sub hg)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Replace precisely the vertices in s. -/
def v23813Hybrid (s : Finset V2383Vertex) (F H : V2383Vertex → G → ℂ) : V2383Vertex → G → ℂ :=
  fun i => if i ∈ s then F i else H i

def v23813Slot (s : Finset V2383Vertex) (j : V2383Vertex) (F H : V2383Vertex → G → ℂ) :
    V2383Vertex → G → ℂ := fun i => if i = j then (fun x => F i x - H i x) else v23813Hybrid s F H i

/-- Exact single-vertex replacement, including conjugate-linear vertices. -/
theorem v23813_raw_slot (s : Finset V2383Vertex) (j : V2383Vertex) (hj : j ∉ s)
    (F H : V2383Vertex → G → ℂ) (z : G × G × G × G) :
    v2385Raw (v23813Hybrid (insert j s) F H) z - v2385Raw (v23813Hybrid s F H) z =
      v2385Raw (v23813Slot s j F H) z := by
  classical
  let E : V2383Vertex → (G → ℂ) → ℂ := fun i f =>
    if (∑ k : Fin 3, (i k).val) % 2 = 0 then f (v2382Vertex i z) else star (f (v2382Vertex i z))
  change (∏ i, E i (v23813Hybrid (insert j s) F H i)) -
    (∏ i, E i (v23813Hybrid s F H i)) = ∏ i, E i (v23813Slot s j F H i)
  have h₁ : (∏ i ∈ Finset.univ.erase j, E i (v23813Hybrid (insert j s) F H i)) =
      ∏ i ∈ Finset.univ.erase j, E i (v23813Hybrid s F H i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hn := (Finset.mem_erase.mp hi).1
    simp [v23813Hybrid, hn]
  have h₂ : (∏ i ∈ Finset.univ.erase j, E i (v23813Slot s j F H i)) =
      ∏ i ∈ Finset.univ.erase j, E i (v23813Hybrid s F H i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [v23813Slot, (Finset.mem_erase.mp hi).1]
  rw [← Finset.prod_erase_mul _ (fun i => E i (v23813Hybrid (insert j s) F H i)) (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ (fun i => E i (v23813Hybrid s F H i)) (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ (fun i => E i (v23813Slot s j F H i)) (Finset.mem_univ j)]
  rw [h₁, h₂]
  simp only [v23813Hybrid, Finset.mem_insert_self, if_true, hj, if_false, v23813Slot, if_pos rfl]
  unfold E
  split_ifs <;> simp [star_sub] <;> ring

theorem v23813_integrable_memLp (F : V2383Vertex → G → ℂ) (hf : ∀ i, MemLp (F i) 2 μ) :
    Integrable (v2385Raw F) (v2381CubeMeasure μ) := by
  let H : V2383Vertex → G → ℂ := fun i => (hf i).aestronglyMeasurable.mk (F i)
  have hm (i : V2383Vertex) : Measurable (H i) :=
    (hf i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he (i : V2383Vertex) : F i =ᵐ[μ] H i := (hf i).aestronglyMeasurable.ae_eq_mk
  exact (v23811_raw_integrable μ H hm (fun i => v23813_mass_finite μ _ ((hf i).congr (he i)))).congr
    (v23813_raw_ae μ F H he).symm

theorem v23813_product_slot (s : Finset V2383Vertex) (j : V2383Vertex) (hj : j ∉ s)
    (F H : V2383Vertex → G → ℂ) (hf : ∀ i, MemLp (F i) 2 μ) (hh : ∀ i, MemLp (H i) 2 μ) :
    v2388Product μ (v23813Hybrid (insert j s) F H) - v2388Product μ (v23813Hybrid s F H) =
      v2388Product μ (v23813Slot s j F H) := by
  unfold v2388Product
  rw [← integral_sub (v23813_integrable_memLp μ _ (by intro i; unfold v23813Hybrid; split_ifs <;> first | exact hf i | exact hh i))
    (v23813_integrable_memLp μ _ (by intro i; unfold v23813Hybrid; split_ifs <;> first | exact hf i | exact hh i))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (v23813_raw_slot s j hj F H)

/-- Quantitative mixed continuity on every L2-bounded set, from eight
single-slot replacements, with no convergence hypothesis. -/
theorem v23813_mixed_difference (F H : V2383Vertex → G → ℂ)
    (hf : ∀ i, MemLp (F i) 2 μ) (hh : ∀ i, MemLp (H i) 2 μ)
    (M ε : ℝ) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hFb : ∀ i, v23813L2 μ (F i) ≤ M) (hHb : ∀ i, v23813L2 μ (H i) ≤ M)
    (hd : ∀ i, v23813L2 μ (fun x => F i x - H i x) ≤ ε) :
    ‖v2388Product μ F - v2388Product μ H‖ ≤ 8 * ε * M^7 := by
  classical
  have step (s : Finset V2383Vertex) (j : V2383Vertex) (hj : j ∉ s) :
      ‖v2388Product μ (v23813Hybrid (insert j s) F H) - v2388Product μ (v23813Hybrid s F H)‖ ≤ ε * M^7 := by
    rw [v23813_product_slot μ s j hj F H hf hh]
    have hb := v23813_real_mixed_L2 μ (v23813Slot s j F H) (by
      intro i; unfold v23813Slot; split_ifs with hi
      · exact (hf i).sub (hh i)
      · unfold v23813Hybrid; split_ifs <;> first | exact hf i | exact hh i)
    apply hb.trans
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have hjb : v23813L2 μ (v23813Slot s j F H j) ≤ ε := by simpa [v23813Slot] using hd j
    have hrest : (∏ i ∈ Finset.univ.erase j, v23813L2 μ (v23813Slot s j F H i)) ≤ M^7 := by
      calc
        _ ≤ ∏ _i ∈ Finset.univ.erase j, M := by
          apply Finset.prod_le_prod
          · intro i hi; exact ENNReal.toReal_nonneg
          · intro i hi
            have hn := (Finset.mem_erase.mp hi).1
            simp only [v23813Slot, hn, if_false, v23813Hybrid]
            split_ifs <;> first | exact hFb i | exact hHb i
        _ = M^7 := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]; norm_num [Fintype.card_fun]
    calc
      _ ≤ M^7 * ε := mul_le_mul hrest hjb ENNReal.toReal_nonneg (pow_nonneg hM _)
      _ = ε * M^7 := mul_comm _ _
  have all (s : Finset V2383Vertex) :
      ‖v2388Product μ (v23813Hybrid s F H) - v2388Product μ H‖ ≤ (s.card:ℝ) * (ε * M^7) := by
    induction s using Finset.induction_on with
    | empty => simp [v23813Hybrid]
    | @insert j s hj ih =>
      let A := v2388Product μ (v23813Hybrid (insert j s) F H)
      let B := v2388Product μ (v23813Hybrid s F H)
      let C := v2388Product μ H
      change ‖A-C‖ ≤ _
      calc
        _ = ‖(A-B)+(B-C)‖ := by congr 1; ring
        _ ≤ ‖A-B‖+‖B-C‖ := norm_add_le _ _
        _ ≤ ε*M^7 + (s.card:ℝ)*(ε*M^7) := add_le_add (step s j hj) ih
        _ = _ := by rw [Finset.card_insert_of_notMem hj]; push_cast; ring
  simpa [v23813Hybrid, Finset.card_univ, Fintype.card_fun, mul_assoc] using all Finset.univ

end CubeContinuity
end
end OpenAI086

#print axioms OpenAI086.v23813_raw_ae
#print axioms OpenAI086.v23813_product_ae
#print axioms OpenAI086.v23813_U_ae
#print axioms OpenAI086.v23813_mass_norm
#print axioms OpenAI086.v23813_mass_finite
#print axioms OpenAI086.v23813_budget_norm
#print axioms OpenAI086.v23813_mixed_L2
#print axioms OpenAI086.v23813_real_mixed_L2
#print axioms OpenAI086.v23813_U_triangle_memLp
#print axioms OpenAI086.v23813_U_le_L2
#print axioms OpenAI086.v23813_U_sub_le
#print axioms OpenAI086.v23813_raw_slot
#print axioms OpenAI086.v23813_integrable_memLp
#print axioms OpenAI086.v23813_product_slot
#print axioms OpenAI086.v23813_mixed_difference

/-! V238.14: the actual circle of length 16 with probability Haar measure.
The lift uses a fixed fundamental domain containing the whole support and the
small positive cube box, not a circle of unspecified length. -/
namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩
abbrev V23814Circle := AddCircle (16:ℝ)
abbrev v23814Haar : Measure V23814Circle := AddCircle.haarAddCircle

def v23814Representative (x : V23814Circle) : ℝ :=
  (AddCircle.measurableEquivIoc (16:ℝ) (-1:ℝ) x).val

def v23814Extend (f : ℝ → ℂ) (x : V23814Circle) : ℂ :=
  if v23814Representative x ∈ Set.Ico (0:ℝ) 1 then f (v23814Representative x) else 0

theorem v23814_rep_coe (x : ℝ) (hx : x ∈ Set.Ioc (-1:ℝ) 15) :
    v23814Representative (x : V23814Circle) = x := by
  have hx' : x ∈ Set.Ioc (-1:ℝ) (-1+16) := by simpa using hx
  change ((AddCircle.equivIoc (16:ℝ) (-1:ℝ)) (x : V23814Circle)).val = x
  rw [AddCircle.equivIoc_coe_eq hx']

theorem v23814_extend_measurable (f : ℝ → ℂ) (hf : Measurable f) : Measurable (v23814Extend f) := by
  have hr : Measurable v23814Representative :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16:ℝ) (-1:ℝ)).measurable
  unfold v23814Extend
  exact (hf.comp hr).piecewise (measurableSet_Ico.preimage hr) measurable_const

theorem v23814_extend_coe (f : ℝ → ℂ) (x : ℝ) (hx : x ∈ Set.Ioc (-1:ℝ) 15) :
    v23814Extend f (x : V23814Circle) = if x ∈ Set.Ico (0:ℝ) 1 then f x else 0 := by
  rw [v23814Extend, v23814_rep_coe x hx]

/-- The exact probability normalization of the interval extension's square mass. -/
theorem v23814_extend_mass (f : ℝ → ℂ) (hf : Measurable f) :
    v23811Mass v23814Haar (v23814Extend f) =
      (1/16:ℝ≥0∞) * ∫⁻ x in Set.Ico (0:ℝ) 1, ‖f x‖ₑ^2 := by
  have hv : (volume : Measure V23814Circle) = (16:ℝ≥0∞) • v23814Haar := by
    simpa [v23814Haar] using (AddCircle.volume_eq_smul_haarAddCircle (T:=(16:ℝ)))
  have hhaar : v23814Haar = (1/16:ℝ≥0∞) • (volume : Measure V23814Circle) := by
    rw [hv, smul_smul]; norm_num
  unfold v23811Mass
  rw [hhaar, lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [← AddCircle.lintegral_preimage (16:ℝ) (-1:ℝ)]
  have he : ∀ᵐ x ∂(volume.restrict (Set.Ioc (-1:ℝ) (-1+16))),
      ‖v23814Extend f (x : V23814Circle)‖ₑ^2 =
        (Set.Ico (0:ℝ) 1).indicator (fun x => ‖f x‖ₑ^2) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' : x ∈ Set.Ioc (-1:ℝ) 15 := by simpa using hx
    rw [v23814_extend_coe f x hx']
    by_cases h : x ∈ Set.Ico (0:ℝ) 1 <;> simp [h]
  rw [lintegral_congr_ae he, lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
  have hs : Set.Ico (0:ℝ) 1 ∩ Set.Ioc (-1:ℝ) (-1+16) = Set.Ico (0:ℝ) 1 := by
    apply Set.inter_eq_left.mpr
    intro x hx; constructor <;> linarith [hx.1,hx.2]
  rw [hs]

/-- Lemma 4.8's normalized interval L2 bound, with the circle normalization
visible before taking the square root. -/
theorem v23814_interval_U (f : ℝ → ℂ) (hf : Measurable f)
    (hfin : (∫⁻ x in Set.Ico (0:ℝ) 1, ‖f x‖ₑ^2) < ⊤) :
    v23810U v23814Haar (v23814Extend f) ≤
      (((1/16:ℝ≥0∞) * ∫⁻ x in Set.Ico (0:ℝ) 1, ‖f x‖ₑ^2) ^ (1/2:ℝ)).toReal := by
  have hm : AEStronglyMeasurable (v23814Extend f) v23814Haar := (v23814_extend_measurable f hf).aestronglyMeasurable
  have hnorm := v23813_mass_norm v23814Haar (v23814Extend f) hm
  have hmem : MemLp (v23814Extend f) 2 v23814Haar := by
    refine ⟨hm, ?_⟩
    rw [hnorm, v23814_extend_mass f hf]
    finiteness
  have h := v23813_U_le_L2 v23814Haar _ hmem
  simpa [v23813L2, hnorm, v23814_extend_mass f hf] using h

/-- The circle version of the actual L2 mixed cube bound. -/
theorem v23814_circle_mixed (F : V2383Vertex → V23814Circle → ℂ)
    (hf : ∀ i, MemLp (F i) 2 v23814Haar) :
    ‖v2388Product v23814Haar F‖ ≤ ∏ i, v23813L2 v23814Haar (F i) := by
  exact v23813_real_mixed_L2 v23814Haar F hf

end
end OpenAI086

#print axioms OpenAI086.v23814_rep_coe
#print axioms OpenAI086.v23814_extend_measurable
#print axioms OpenAI086.v23814_extend_coe
#print axioms OpenAI086.v23814_extend_mass
#print axioms OpenAI086.v23814_interval_U
#print axioms OpenAI086.v23814_circle_mixed

namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section
local instance : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

def v23814Arc (r : ℝ) : Set V23814Circle := v23814Representative ⁻¹' Set.Icc 0 r

theorem v23814_arc_measurable (r : ℝ) : MeasurableSet (v23814Arc r) :=
  measurableSet_Icc.preimage (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16:ℝ) (-1:ℝ)).measurable)

theorem v23814_arc_mass (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    v23814Haar (v23814Arc r) = (1/16:ℝ≥0∞) * ENNReal.ofReal r := by
  have hv : (volume : Measure V23814Circle) = (16:ℝ≥0∞) • v23814Haar := by
    simpa [v23814Haar] using (AddCircle.volume_eq_smul_haarAddCircle (T:=(16:ℝ)))
  have hhaar : v23814Haar = (1/16:ℝ≥0∞) • (volume : Measure V23814Circle) := by
    rw [hv, smul_smul]; norm_num
  rw [hhaar, Measure.smul_apply, smul_eq_mul,
    AddCircle.add_projection_respects_measure (16:ℝ) (-1:ℝ) (v23814_arc_measurable r)]
  have he : (QuotientAddGroup.mk : ℝ → V23814Circle) ⁻¹' v23814Arc r ∩ Set.Ioc (-1:ℝ) (-1+16) = Set.Icc 0 r := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      have hwin : x ∈ Set.Ioc (-1:ℝ) 15 := by simpa using hx'
      change v23814Representative (x : V23814Circle) ∈ Set.Icc 0 r at hx
      rwa [v23814_rep_coe x hwin] at hx
    · intro hx
      have hwin : x ∈ Set.Ioc (-1:ℝ) 15 := by constructor <;> linarith [hx.1,hx.2]
      constructor
      · change v23814Representative (x : V23814Circle) ∈ Set.Icc 0 r
        rwa [v23814_rep_coe x hwin]
      · simpa using hwin
  rw [he, Real.volume_Icc, sub_zero]

def v23814Good : Set (V23814Circle × V23814Circle × V23814Circle × V23814Circle) :=
  {z | ∀ i : V2383Vertex, v23814Representative (v2382Vertex i z) ∈ Set.Ico (0:ℝ) 1}

theorem v23814_good_measurable : MeasurableSet v23814Good := by
  have hr : Measurable v23814Representative :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (16:ℝ) (-1:ℝ)).measurable
  have he : v23814Good = ⋂ i : V2383Vertex, (v23814Representative ∘ v2382Vertex i) ⁻¹' Set.Ico (0:ℝ) 1 := by
    ext z; simp [v23814Good]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_Ico.preimage (hr.comp (v2382_binary_vertex v23814Haar i).measurable))

def v23814Box : Set (V23814Circle × V23814Circle × V23814Circle × V23814Circle) :=
  (v23814Arc (1/4)).prod ((v23814Arc (1/8)).prod ((v23814Arc (1/8)).prod (v23814Arc (1/8))))

theorem v23814_box_subset : v23814Box ⊆ v23814Good := by
  rintro ⟨x,a,b,c⟩ hz i
  let X := v23814Representative x
  let A := v23814Representative a
  let B := v23814Representative b
  let C := v23814Representative c
  have hx : (X : V23814Circle) = x := AddCircle.coe_equivIoc
  have ha : (A : V23814Circle) = a := AddCircle.coe_equivIoc
  have hb : (B : V23814Circle) = b := AddCircle.coe_equivIoc
  have hc : (C : V23814Circle) = c := AddCircle.coe_equivIoc
  have hreal := v2387_positive_box X A B C hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 i
  have hwin : v2382Vertex i (X,A,B,C) ∈ Set.Ioc (-1:ℝ) 15 := by
    constructor <;> linarith [hreal.1,hreal.2]
  have hcoe : ((v2382Vertex i (X,A,B,C) : ℝ) : V23814Circle) = v2382Vertex i (x,a,b,c) := by
    unfold v2382Vertex
    split_ifs <;> simp [AddCircle.coe_add, hx, ha, hb, hc]
  rw [← hcoe, v23814_rep_coe _ hwin]
  exact hreal

theorem v23814_box_mass : v2381CubeMeasure v23814Haar v23814Box = (1/134217728:ℝ≥0∞) := by
  unfold v2381CubeMeasure v23814Box
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  norm_num [v23814_arc_mass]

/-- Exact positive lower bound for the interval-indicator denominator of
Lemma 4.9, on the probability circle of length 16. -/
theorem v23814_indicator_positive :
    0 < (v2388Product v23814Haar (fun _ => v23814Extend (fun _ => (1:ℂ)))).re := by
  have hraw : v2385Raw (fun _ => v23814Extend (fun _ => (1:ℂ))) =
      v23814Good.indicator (fun _ => (1:ℂ)) := by
    funext z
    by_cases hz : z ∈ v23814Good
    · rw [Set.indicator_of_mem hz]
      unfold v2385Raw
      have h (i : V2383Vertex) : v23814Extend (fun _ => (1:ℂ)) (v2382Vertex i z) = 1 := by
        simp [v23814Extend, hz i]
      simp [h]
    · rw [Set.indicator_of_notMem hz]
      change ¬ ∀ i, v23814Representative (v2382Vertex i z) ∈ Set.Ico (0:ℝ) 1 at hz
      push_neg at hz
      obtain ⟨i,hi⟩ := hz
      unfold v2385Raw
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [v23814Extend, hi]
  unfold v2388Product
  rw [hraw, integral_indicator v23814_good_measurable, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, Complex.real_smul, mul_one, Complex.ofReal_re]
  have hpos : (0:ℝ≥0∞) < v2381CubeMeasure v23814Haar v23814Good := by
    have hm := measure_mono (μ:=v2381CubeMeasure v23814Haar) v23814_box_subset
    rw [v23814_box_mass] at hm
    exact (by norm_num : (0:ℝ≥0∞) < 1/134217728).trans_le hm
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

end
end OpenAI086

#print axioms OpenAI086.v23814_arc_measurable
#print axioms OpenAI086.v23814_arc_mass
#print axioms OpenAI086.v23814_good_measurable
#print axioms OpenAI086.v23814_box_subset
#print axioms OpenAI086.v23814_box_mass
#print axioms OpenAI086.v23814_indicator_positive

/-! V238.15: concrete period-16 cyclic mesh, interval cell means, and
quadrature. V238.16: comparison of the actual cube samples. These
source candidates are not a substitute for the pinned Lean build. -/
namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

/-- The exact cyclic homomorphism j ↦ j/L mod 16. -/
def v23815Grid (L : ℕ) (hL : 0 < L) : ZMod (16*L) →+ V23814Circle := by
  letI : NeZero (16*L) := ⟨by omega⟩
  refine ZMod.lift (16*L) ⟨AddMonoidHom.mk' (fun j : ℤ => ((j / (L:ℝ) : ℝ) : V23814Circle))
    (by intro a b; push_cast; simp [add_div]), ?_⟩
  have h : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have he : ((16:ℝ)*(L:ℝ))/(L:ℝ) = 16 := by field_simp
  simpa [he]

theorem v23815_grid_int (L : ℕ) (hL : 0 < L) (j : ℤ) :
    v23815Grid L hL (j : ZMod (16*L)) = ((j / (L:ℝ) : ℝ) : V23814Circle) := by
  simp [v23815Grid]

theorem v23815_grid_nat (L : ℕ) (hL : 0 < L) (j : ℕ) :
    v23815Grid L hL (j : ZMod (16*L)) = ((j / (L:ℝ) : ℝ) : V23814Circle) := by
  simpa using v23815_grid_int L hL (j:ℤ)

theorem v23815_grid_val (L : ℕ) (hL : 0 < L) (j : ZMod (16*L)) :
    v23815Grid L hL j = ((j.val / (L:ℝ) : ℝ) : V23814Circle) := by
  letI : NeZero (16*L) := ⟨by omega⟩
  rw [← v23815_grid_nat L hL, ZMod.natCast_zmod_val]

/-- Genuine real cell averages, not endpoint samples. -/
def v23815CellMean (L : ℕ) (f : ℝ → ℂ) (j : ℕ) : ℂ :=
  (L:ℝ) • ∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, f x

theorem v23815_cell_mean_bound (L j : ℕ) (hL : 0 < L) (f : ℝ → ℂ)
    (M : ℝ) (h : ∀ x ∈ Set.Ioc ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L), ‖f x‖ ≤ M) :
    ‖v23815CellMean L f j‖ ≤ M := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hlen : (((j+1:ℕ):ℝ)/L) - (j:ℝ)/L = 1/(L:ℝ) := by push_cast; ring
  have hab : (j:ℝ)/L ≤ ((j+1:ℕ):ℝ)/L := by linarith [show 0 < 1/(L:ℝ) by positivity]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=f) (a:=(j:ℝ)/L) (b:=((j+1:ℕ):ℝ)/L) (C:=M) (by simpa [Set.uIoc_of_le hab] using h)
  rw [hlen, abs_of_pos (by positivity : 0 < 1/(L:ℝ))] at hi
  rw [v23815CellMean, norm_smul, Real.norm_eq_abs, abs_of_pos hL']
  calc
    _ ≤ (L:ℝ) * (M * (1/(L:ℝ))) := mul_le_mul_of_nonneg_left hi hL'.le
    _ = M := by field_simp

theorem v23815_cell_mean_sub (L j : ℕ) (hL : 0 < L) (f g : ℝ → ℂ)
    (hf : IntervalIntegrable f volume ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L))
    (hg : IntervalIntegrable g volume ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L)) :
    v23815CellMean L f j - v23815CellMean L g j = v23815CellMean L (fun x => f x-g x) j := by
  unfold v23815CellMean
  rw [intervalIntegral.integral_sub hf hg, smul_sub]

theorem v23815_cell_mean_const (L j : ℕ) (hL : 0 < L) (z : ℂ) :
    v23815CellMean L (fun _ => z) j = z := by
  have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold v23815CellMean
  rw [intervalIntegral.integral_const, smul_smul]
  have he : (L:ℝ) * ((((j+1:ℕ):ℝ)/L)-(j:ℝ)/L) = 1 := by push_cast; field_simp; ring
  rw [he, one_smul]

/-- Uniform local oscillation controls the actual cell-mean error. -/
theorem v23815_cell_sample_error (L j : ℕ) (hL : 0 < L) (f : ℝ → ℂ) (ε : ℝ)
    (hf : IntervalIntegrable f volume ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L))
    (h : ∀ x ∈ Set.Ioc ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L), ‖f x-f ((j:ℝ)/L)‖ ≤ ε) :
    ‖v23815CellMean L f j-f ((j:ℝ)/L)‖ ≤ ε := by
  rw [← v23815_cell_mean_const L j hL (f ((j:ℝ)/L)),
    v23815_cell_mean_sub L j hL f _ hf intervalIntegrable_const]
  exact v23815_cell_mean_bound L j hL _ ε h

/-- Exact partition of the real interval integral into N mesh cells. -/
theorem v23815_integral_partition (L N : ℕ) (f : ℝ → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) :
    (∑ j ∈ Finset.range N, ∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, f x) =
      ∫ x in (0:ℝ)..(N:ℝ)/L, f x := by
  simpa using (intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun j : ℕ => (j:ℝ)/L) (n:=N) (fun k _ => hf _ _))

/-- Probability Haar integration is exactly the mean of the 16L real
cell averages of the periodic lift. This is an equality of integrals. -/
theorem v23815_haar_cell_mean (L : ℕ) (hL : 0 < L) (f : V23814Circle → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:V23814Circle)) volume a b) :
    (∫ x, f x ∂v23814Haar) =
      ((16*(L:ℝ))⁻¹) • ∑ j ∈ Finset.range (16*L),
        v23815CellMean L (fun x : ℝ => f (x:V23814Circle)) j := by
  have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have he : (((16*L:ℕ):ℝ)/L) = 16 := by push_cast; field_simp
  have hp := v23815_integral_partition L (16*L) (fun x : ℝ => f (x:V23814Circle)) hf
  rw [he] at hp
  rw [v23814Haar, AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (16:ℝ) 0 f]
  simp only [zero_add, v23815CellMean, ← Finset.smul_sum, smul_smul, hp]
  congr 1
  field_simp

/-- Circle grid quadrature at the actual mesh points, with no assumed
quadrature identity. The modulus bound is supplied on each real cell. -/
theorem v23815_haar_quadrature (L : ℕ) (hL : 0 < L) (f : V23814Circle → ℂ) (ε : ℝ)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:V23814Circle)) volume a b)
    (h : ∀ j < 16*L, ∀ x ∈ Set.Ioc ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L),
      ‖f (x:V23814Circle)-f (((j:ℝ)/L:ℝ):V23814Circle)‖ ≤ ε) :
    ‖(∫ x, f x ∂v23814Haar) - ((16*(L:ℝ))⁻¹) •
      ∑ j ∈ Finset.range (16*L), f (v23815Grid L hL (j:ZMod (16*L)))‖ ≤ ε := by
  have hp : (0:ℝ) < 16*(L:ℝ) := by positivity
  rw [v23815_haar_cell_mean L hL f hf, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), ← Finset.sum_sub_distrib]
  have hs : ‖∑ j ∈ Finset.range (16*L),
      (v23815CellMean L (fun x : ℝ => f (x:V23814Circle)) j -
        f (v23815Grid L hL (j:ZMod (16*L))))‖ ≤ (16*(L:ℝ))*ε := by
    calc
      _ ≤ ∑ j ∈ Finset.range (16*L), ‖v23815CellMean L (fun x : ℝ => f (x:V23814Circle)) j -
        f (v23815Grid L hL (j:ZMod (16*L)))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (16*L), ε := by
        apply Finset.sum_le_sum
        intro j hj
        rw [v23815_grid_nat]
        exact v23815_cell_sample_error L j hL _ ε (hf _ _) (h j (Finset.mem_range.mp hj))
      _ = _ := by simp [Finset.sum_const]; push_cast; ring
  calc
    _ ≤ (16*(L:ℝ))⁻¹ * ((16*(L:ℝ))*ε) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hp.le)
    _ = ε := by field_simp

/-- The grid embedding commutes with every cube vertex. -/
theorem v23816_grid_vertex (L : ℕ) (hL : 0 < L) (ω : V2383Vertex)
    (z : ZMod (16*L) × ZMod (16*L) × ZMod (16*L) × ZMod (16*L)) :
    v23815Grid L hL (v2382Vertex ω z) = v2382Vertex ω
      (v23815Grid L hL z.1, v23815Grid L hL z.2.1,
        v23815Grid L hL z.2.2.1, v23815Grid L hL z.2.2.2) := by
  unfold v2382Vertex
  split_ifs <;> simp

theorem v23816_grid_raw (L : ℕ) (hL : 0 < L) (F : V2383Vertex → V23814Circle → ℂ)
    (z : ZMod (16*L) × ZMod (16*L) × ZMod (16*L) × ZMod (16*L)) :
    v2385Raw (fun i j => F i (v23815Grid L hL j)) z = v2385Raw F
      (v23815Grid L hL z.1, v23815Grid L hL z.2.1,
        v23815Grid L hL z.2.2.1, v23815Grid L hL z.2.2.2) := by
  unfold v2385Raw
  apply Finset.prod_congr rfl
  intro i hi
  rw [v23816_grid_vertex]

/-- Actual cube sampling error, uniform in the four mesh coordinates. -/
theorem v23816_raw_sample_error {G : Type*} [AddCommGroup G]
    (F H : V2383Vertex → G → ℂ) (z w : G × G × G × G) (ε : ℝ)
    (hf : ∀ i x, ‖F i x‖ ≤ 1) (hh : ∀ i x, ‖H i x‖ ≤ 1)
    (hd : ∀ i, ‖F i (v2382Vertex i z)-H i (v2382Vertex i w)‖ ≤ ε) :
    ‖v2385Raw F z-v2385Raw H w‖ ≤ 8*ε := by
  unfold v2385Raw
  apply (v238_bounded_product_diff Finset.univ _ _ (by intro i hi; split_ifs <;> simpa using hf i _) (by intro i hi; split_ifs <;> simpa using hh i _)).trans
  calc
    _ ≤ ∑ _i : V2383Vertex, ε := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs <;> simpa [← star_sub] using hd i
    _ = 8*ε := by norm_num [Finset.sum_const, Fintype.card_fun, V2383Vertex]

/-- Any four lifted sample displacements at most 1/L give a vertex
error at most 4/L; this is the geometric source of the modulus scale. -/
theorem v23816_vertex_displacement (ω : V2383Vertex)
    (z w : ℝ × ℝ × ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h0 : |z.1-w.1| ≤ r) (h1 : |z.2.1-w.2.1| ≤ r)
    (h2 : |z.2.2.1-w.2.2.1| ≤ r) (h3 : |z.2.2.2-w.2.2.2| ≤ r) :
    |v2382Vertex ω z-v2382Vertex ω w| ≤ 4*r := by
  unfold v2382Vertex
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

end
end OpenAI086

#print axioms OpenAI086.v23815_grid_int
#print axioms OpenAI086.v23815_grid_nat
#print axioms OpenAI086.v23815_grid_val
#print axioms OpenAI086.v23815_cell_mean_bound
#print axioms OpenAI086.v23815_cell_mean_sub
#print axioms OpenAI086.v23815_cell_mean_const
#print axioms OpenAI086.v23815_cell_sample_error
#print axioms OpenAI086.v23815_integral_partition
#print axioms OpenAI086.v23815_haar_cell_mean
#print axioms OpenAI086.v23815_haar_quadrature
#print axioms OpenAI086.v23816_grid_vertex
#print axioms OpenAI086.v23816_grid_raw
#print axioms OpenAI086.v23816_raw_sample_error
#print axioms OpenAI086.v23816_vertex_displacement

namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section

/-- Exact finite vertex permutation: retain all increments and replace
only the base point by the selected vertex. -/
def v23816VertexEquiv {G : Type*} [AddCommGroup G] (ω : V2383Vertex) :
    (G × G × G × G) ≃ (G × G × G × G) where
  toFun z := (v2382Vertex ω z,z.2)
  invFun z := (z.1 - v2382Vertex ω (0,z.2),z.2)
  left_inv z := by
    rcases z with ⟨x,a,b,c⟩
    simp only [v2382Vertex, Prod.mk.injEq]
    (try constructor) <;> split_ifs <;> abel
  right_inv z := by
    rcases z with ⟨x,a,b,c⟩
    simp only [v2382Vertex, Prod.mk.injEq]
    (try constructor) <;> split_ifs <;> abel

theorem v23816_vertex_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (ω : V2383Vertex) (p : G → ℝ) :
    (∑ z : G × G × G × G, p (v2382Vertex ω z)) = (Fintype.card G:ℝ)^3 * ∑ x, p x := by
  have h := Equiv.sum_comp (v23816VertexEquiv (G:=G) ω) (fun z : G × G × G × G => p z.1)
  change (∑ z : G × G × G × G, p (v2382Vertex ω z)) = _ at h
  rw [h]
  simp [Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- The cyclic perturbation bound holds for every finite additive group.
The raw cube sum is unnormalized here so no divisions obscure the count. -/
theorem v23816_finite_cube_diff {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖(∑ z : G × G × G × G, v2385Raw (fun _ => f) z) -
      (∑ z : G × G × G × G, v2385Raw (fun _ => g) z)‖ ≤
      8*(Fintype.card G:ℝ)^3 * ∑ x, ‖f x-g x‖ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z : G × G × G × G, ‖v2385Raw (fun _ => f) z - v2385Raw (fun _ => g) z‖ := norm_sum_le _ _
    _ ≤ ∑ z : G × G × G × G, ∑ ω : V2383Vertex, ‖f (v2382Vertex ω z)-g (v2382Vertex ω z)‖ := by
      apply Finset.sum_le_sum
      intro z hz
      unfold v2385Raw
      apply (v238_bounded_product_diff Finset.univ _ _ (by intro i hi; split_ifs <;> simpa using hf _) (by intro i hi; split_ifs <;> simpa using hg _)).trans
      apply Finset.sum_le_sum
      intro i hi
      split_ifs <;> simp [← star_sub]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [v23816_vertex_sum]
      norm_num [Finset.sum_const, Fintype.card_fun, V2383Vertex]
      ring

/-- The L1 error of the actual cell averages is bounded by the real
interval L1 error. The left hand side is normalized by L. -/
theorem v23816_cell_L1_contract (L : ℕ) (hL : 0 < L) (f g : ℝ → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (hd : ∀ a b : ℝ, IntervalIntegrable (fun x => ‖f x-g x‖) volume a b) :
    (∑ j ∈ Finset.range L, ‖v23815CellMean L f j-v23815CellMean L g j‖) / (L:ℝ) ≤
      ∫ x in (0:ℝ)..1, ‖f x-g x‖ := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  apply (div_le_iff₀ hp).mpr
  have hpart := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun j : ℕ => (j:ℝ)/L) (n:=L) (fun k _ => hd _ _)
  have he : ((L:ℝ)/L) = 1 := div_self hp.ne'
  simp only [Nat.cast_zero, zero_div, he] at hpart
  calc
    _ ≤ ∑ j ∈ Finset.range L, (L:ℝ) * ∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, ‖f x-g x‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [v23815_cell_mean_sub L j hL f g (hf _ _) (hg _ _), v23815CellMean,
        norm_smul, Real.norm_eq_abs, abs_of_pos hp]
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply intervalIntegral.norm_integral_le_integral_norm
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hp.le
    _ = _ := by rw [← Finset.mul_sum, hpart]; ring

/-- Lower bound on the normalized discrete eighth power, eventually,
from convergence and a positive continuous cube lower bound. -/
theorem v23816_ratio_eventual {ι : Type*} (l : Filter ι) (N D : ι → ℝ)
    (a b δ : ℝ) (hδ : 0 < δ) (ha : δ^8 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hN : Tendsto N l (𝓝 a)) (hD : Tendsto D l (𝓝 b)) :
    ∀ᶠ n in l, δ^8/2 ≤ N n / D n := by
  have hr := v2384_normalized_limit l N D a b hN hD hb
  have ha0 : 0 ≤ a := (pow_nonneg hδ.le _).trans ha
  have hratio : δ^8 ≤ a/b := by
    apply (le_div_iff₀ hb).mpr
    calc
      δ^8*b ≤ δ^8*1 := mul_le_mul_of_nonneg_left hb1 (pow_nonneg hδ.le _)
      _ ≤ a := by simpa using ha
  have hstrict : δ^8/2 < a/b := by nlinarith [show 0 < δ^8 by positivity]
  filter_upwards [(tendsto_order.mp hr).1 _ hstrict] with n hn
  exact hn.le

end
end OpenAI086

#print axioms OpenAI086.v23816_vertex_sum
#print axioms OpenAI086.v23816_finite_cube_diff
#print axioms OpenAI086.v23816_cell_L1_contract
#print axioms OpenAI086.v23816_ratio_eventual

namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

/-- Replacement of one probability measure under a uniform section error.
This is the tensorization step: no number-of-grid-points loss is incurred. -/
theorem v23816_replace_inner {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν ρ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (F : X × Y → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) (ε : ℝ)
    (h : ∀ x, ‖(∫ y, F (x,y) ∂ν) - ∫ y, F (x,y) ∂ρ‖ ≤ ε) :
    ‖(∫ z, F z ∂(μ.prod ν))-(∫ z, F z ∂(μ.prod ρ))‖ ≤ ε := by
  let U := fun x => ∫ y, F (x,y) ∂ν
  let V := fun x => ∫ y, F (x,y) ∂ρ
  have hU : Measurable U := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hV : Measurable V := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hiU : Integrable U μ := v2388_bounded_integrable μ U hU
    (v2388_section_bound ν (fun x y => F (x,y)) (fun x y => hB (x,y)))
  have hiV : Integrable V μ := v2388_bounded_integrable μ V hV
    (v2388_section_bound ρ (fun x y => F (x,y)) (fun x y => hB (x,y)))
  rw [v2388_fubini μ ν F hF hB, v2388_fubini μ ρ F hF hB]
  change ‖(∫ x, U x ∂μ)-(∫ x, V x ∂μ)‖ ≤ ε
  rw [← integral_sub hiU hiV]
  exact norm_integral_le_of_norm_le_const (μ:=μ) (Filter.Eventually.of_forall h)

/-- Four uniform coordinate replacement bounds sum without a mesh-size
factor. This statement is deliberately separated from construction of the
atomic grid measure, which is a remaining analytic integration step. -/
theorem v23816_four_replacements (a b c d e : ℂ) (ε : ℝ)
    (h1 : ‖a-b‖ ≤ ε) (h2 : ‖b-c‖ ≤ ε) (h3 : ‖c-d‖ ≤ ε) (h4 : ‖d-e‖ ≤ ε) :
    ‖a-e‖ ≤ 4*ε := by
  have ht1 := norm_add_le (a-b) (b-c)
  have ht2 := norm_add_le ((a-b)+(b-c)) (c-d)
  have ht3 := norm_add_le (((a-b)+(b-c))+(c-d)) (d-e)
  rw [show a-e = (((a-b)+(b-c))+(c-d))+(d-e) by ring]
  linarith

end
end OpenAI086

#print axioms OpenAI086.v23816_replace_inner
#print axioms OpenAI086.v23816_four_replacements

namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

/-- Uniform empirical probability on the actual period-16 mesh. -/
def v23817GridMeasure (L : ℕ) (hL : 0 < L) : Measure V23814Circle :=
  ((16*(L:ℝ≥0∞))⁻¹) • ∑ j ∈ Finset.range (16*L),
    Measure.dirac (v23815Grid L hL (j:ZMod (16*L)))

theorem v23817_grid_probability (L : ℕ) (hL : 0 < L) :
    IsProbabilityMeasure (v23817GridMeasure L hL) := by
  have h0 : (16*(L:ℝ≥0∞)) ≠ 0 := by positivity
  have ht : (16*(L:ℝ≥0∞)) ≠ ⊤ := by simp
  constructor
  simp [v23817GridMeasure, Measure.smul_apply, Measure.finset_sum_apply,
    Finset.sum_const, nsmul_eq_mul, ENNReal.inv_mul_cancel h0 ht]

/-- Bochner integral against the atomic mesh is exactly the finite average. -/
theorem v23817_grid_integral (L : ℕ) (hL : 0 < L) (f : V23814Circle → ℂ)
    (hf : Measurable f) :
    (∫ x, f x ∂v23817GridMeasure L hL) = ((16*(L:ℝ))⁻¹) •
      ∑ j ∈ Finset.range (16*L), f (v23815Grid L hL (j:ZMod (16*L))) := by
  unfold v23817GridMeasure
  rw [integral_smul_measure, integral_finset_sum_measure]
  · simp [integral_dirac, ENNReal.toReal_mul, ENNReal.toReal_inv]
  · intro j hj
    exact integrable_dirac' hf.stronglyMeasurable (by simp)

/-- The earlier cell quadrature bound now compares actual measures. -/
theorem v23817_grid_quadrature (L : ℕ) (hL : 0 < L) (f : V23814Circle → ℂ) (ε : ℝ)
    (hm : Measurable f)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:V23814Circle)) volume a b)
    (h : ∀ j < 16*L, ∀ x ∈ Set.Ioc ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L),
      ‖f (x:V23814Circle)-f (((j:ℝ)/L:ℝ):V23814Circle)‖ ≤ ε) :
    ‖(∫ x, f x ∂v23814Haar) - ∫ x, f x ∂v23817GridMeasure L hL‖ ≤ ε := by
  rw [v23817_grid_integral L hL f hm]
  exact v23815_haar_quadrature L hL f ε hf h

/-- Replace the outer measure using Fubini, without a mesh-size loss. -/
theorem v23817_replace_outer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (F : X × Y → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) (ε : ℝ)
    (h : ∀ y, ‖(∫ x, F (x,y) ∂μ) - ∫ x, F (x,y) ∂ν‖ ≤ ε) :
    ‖(∫ z, F z ∂(μ.prod ρ))-(∫ z, F z ∂(ν.prod ρ))‖ ≤ ε := by
  let G : Y × X → ℂ := fun z => F (z.2,z.1)
  have hG : Measurable G := hF.comp (by fun_prop)
  have hGB : ∀ z, ‖G z‖ ≤ 1 := fun z => hB (z.2,z.1)
  have hh := v23816_replace_inner ρ μ ν G hG hGB ε h
  rw [v2388_fubini ρ μ G hG hGB, v2388_fubini ρ ν G hG hGB] at hh
  rw [v2388_fubini μ ρ F hF hB, v2388_fubini ν ρ F hF hB,
    v2388_swap_integral μ ρ F hF hB, v2388_swap_integral ν ρ F hF hB]
  exact hh

/-- Two independent coordinate errors add. Allows different bounds. -/
theorem v23817_product_quadrature {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (ρ σ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (F : X × Y → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) (a b : ℝ)
    (hx : ∀ y, ‖(∫ x, F (x,y) ∂μ) - ∫ x, F (x,y) ∂ν‖ ≤ a)
    (hy : ∀ x, ‖(∫ y, F (x,y) ∂ρ) - ∫ y, F (x,y) ∂σ‖ ≤ b) :
    ‖(∫ z, F z ∂(μ.prod ρ))-(∫ z, F z ∂(ν.prod σ))‖ ≤ a+b := by
  have h1 := v23817_replace_outer μ ν ρ F hF hB a hx
  have h2 := v23816_replace_inner ν ρ σ F hF hB b hy
  let A := ∫ z, F z ∂(μ.prod ρ)
  let B := ∫ z, F z ∂(ν.prod ρ)
  let C := ∫ z, F z ∂(ν.prod σ)
  change ‖A-C‖ ≤ a+b
  rw [show A-C = (A-B)+(B-C) by ring]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Four-dimensional quadrature follows from uniform one-dimensional
section errors; no four-dimensional approximation assumption is made. -/
theorem v23817_four_quadrature {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : X × X × X × X → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) (ε : ℝ)
    (h0 : ∀ a b c, ‖(∫ x, F (x,a,b,c) ∂μ) - ∫ x, F (x,a,b,c) ∂ν‖ ≤ ε)
    (h1 : ∀ x b c, ‖(∫ a, F (x,a,b,c) ∂μ) - ∫ a, F (x,a,b,c) ∂ν‖ ≤ ε)
    (h2 : ∀ x a c, ‖(∫ b, F (x,a,b,c) ∂μ) - ∫ b, F (x,a,b,c) ∂ν‖ ≤ ε)
    (h3 : ∀ x a b, ‖(∫ c, F (x,a,b,c) ∂μ) - ∫ c, F (x,a,b,c) ∂ν‖ ≤ ε) :
    ‖(∫ z, F z ∂(μ.prod (μ.prod (μ.prod μ)))) -
      ∫ z, F z ∂(ν.prod (ν.prod (ν.prod ν)))‖ ≤ 4*ε := by
  have htail : ∀ x a, ‖(∫ z : X × X, F (x,a,z.1,z.2) ∂(μ.prod μ)) -
      ∫ z : X × X, F (x,a,z.1,z.2) ∂(ν.prod ν)‖ ≤ ε+ε := by
    intro x a
    exact v23817_product_quadrature μ ν μ ν (fun z => F (x,a,z.1,z.2))
      (hF.comp (by fun_prop)) (fun z => hB (x,a,z.1,z.2)) ε ε (h2 x a) (h3 x a)
  have hthree : ∀ x, ‖(∫ z : X × X × X, F (x,z) ∂(μ.prod (μ.prod μ))) -
      ∫ z : X × X × X, F (x,z) ∂(ν.prod (ν.prod ν))‖ ≤ ε+(ε+ε) := by
    intro x
    exact v23817_product_quadrature μ ν (μ.prod μ) (ν.prod ν) (fun z => F (x,z))
      (hF.comp (by fun_prop)) (fun z => hB (x,z)) ε (ε+ε)
      (fun z => h1 x z.1 z.2) (htail x)
  have hh := v23817_product_quadrature μ ν (μ.prod (μ.prod μ)) (ν.prod (ν.prod ν))
    F hF hB ε (ε+(ε+ε)) (fun z => h0 z.1 z.2.1 z.2.2) hthree
  convert hh using 1 <;> ring

end
end OpenAI086

#print axioms OpenAI086.v23817_grid_probability
#print axioms OpenAI086.v23817_grid_integral
#print axioms OpenAI086.v23817_grid_quadrature
#print axioms OpenAI086.v23817_replace_outer
#print axioms OpenAI086.v23817_product_quadrature
#print axioms OpenAI086.v23817_four_quadrature

namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

/-- A section of the actual four-dimensional torus kernel. -/
def v23817Section (F : V23814Circle × V23814Circle × V23814Circle × V23814Circle → ℂ)
    (i : Fin 4) (z : V23814Circle × V23814Circle × V23814Circle × V23814Circle)
    (u : V23814Circle) : ℂ :=
  if i = 0 then F (u,z.2)
  else if i = 1 then F (z.1,u,z.2.2)
  else if i = 2 then F (z.1,z.2.1,u,z.2.2.2)
  else F (z.1,z.2.1,z.2.2.1,u)

theorem v23817_section_measurable
    (F : V23814Circle × V23814Circle × V23814Circle × V23814Circle → ℂ)
    (hF : Measurable F) (i : Fin 4) (z : V23814Circle × V23814Circle × V23814Circle × V23814Circle) :
    Measurable (v23817Section F i z) := by
  unfold v23817Section
  split_ifs <;> exact hF.comp (by fun_prop)

/-- Quantitative product quadrature on the actual circle. The hypotheses
are one-dimensional interval integrability and a mesh oscillation bound,
not a presumed four-dimensional quadrature identity. -/
theorem v23817_circle_quadrature (L : ℕ) (hL : 0 < L)
    (F : V23814Circle × V23814Circle × V23814Circle × V23814Circle → ℂ)
    (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) (ε : ℝ)
    (hi : ∀ i z (a b : ℝ), IntervalIntegrable
      (fun x : ℝ => v23817Section F i z (x:V23814Circle)) volume a b)
    (hm : ∀ i z j, j < 16*L → ∀ x ∈ Set.Ioc ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L),
      ‖v23817Section F i z (x:V23814Circle) -
        v23817Section F i z (((j:ℝ)/L:ℝ):V23814Circle)‖ ≤ ε) :
    ‖(∫ z, F z ∂v2381CubeMeasure v23814Haar) -
      ∫ z, F z ∂v2381CubeMeasure (v23817GridMeasure L hL)‖ ≤ 4*ε := by
  letI : IsProbabilityMeasure (v23817GridMeasure L hL) := v23817_grid_probability L hL
  have hs : ∀ i z, ‖(∫ x, v23817Section F i z x ∂v23814Haar) -
      ∫ x, v23817Section F i z x ∂v23817GridMeasure L hL‖ ≤ ε := by
    intro i z
    exact v23817_grid_quadrature L hL _ ε (v23817_section_measurable F hF i z)
      (hi i z) (hm i z)
  unfold v2381CubeMeasure
  apply v23817_four_quadrature v23814Haar (v23817GridMeasure L hL) F hF hB ε
  · intro a b c
    simpa [v23817Section] using hs 0 (0,a,b,c)
  · intro x b c
    simpa [v23817Section] using hs 1 (x,0,b,c)
  · intro x a c
    simpa [v23817Section] using hs 2 (x,a,0,c)
  · intro x a b
    simpa [v23817Section] using hs 3 (x,a,b,0)

/-- A vanishing section modulus yields convergence of empirical product
integrals. Compactness/uniform continuity must still supply the modulus
for the intended continuous approximants. -/
theorem v23817_circle_limit
    (F : V23814Circle × V23814Circle × V23814Circle × V23814Circle → ℂ)
    (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1)
    (hi : ∀ i z (a b : ℝ), IntervalIntegrable
      (fun x : ℝ => v23817Section F i z (x:V23814Circle)) volume a b)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i z j, j < 16*(n+1) →
      ∀ x ∈ Set.Ioc ((j:ℝ)/((n+1:ℕ):ℝ)) (((j+1:ℕ):ℝ)/((n+1:ℕ):ℝ)),
      ‖v23817Section F i z (x:V23814Circle) -
        v23817Section F i z (((j:ℝ)/((n+1:ℕ):ℝ):ℝ):V23814Circle)‖ ≤ ε) :
    Tendsto (fun n : ℕ => ∫ z, F z ∂v2381CubeMeasure (v23817GridMeasure (n+1) (by omega)))
      atTop (𝓝 (∫ z, F z ∂v2381CubeMeasure v23814Haar)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hm (ε/8) (by positivity)] with n hn
  rw [dist_eq_norm, norm_sub_rev]
  exact (v23817_circle_quadrature (n+1) (by omega) F hF hB (ε/8) hi hn).trans_lt (by linarith)

end
end OpenAI086

#print axioms OpenAI086.v23817_section_measurable
#print axioms OpenAI086.v23817_circle_quadrature
#print axioms OpenAI086.v23817_circle_limit
