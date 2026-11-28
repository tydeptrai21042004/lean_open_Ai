import OpenAI086.Native.LocalForm

/-! The differential kernel W on p. 5 of the manuscript. The jet
functions below stand for the actual derivatives of ω and φ, with the
successive HasDerivAt relations as hypotheses. The four directional
factorizations are proved explicitly. Compact support and Gevrey bounds
for a particular pair of cutoffs are not assumed to have been constructed.
Uncompiled source candidates. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory Set Filter Topology intervalIntegral

/-- ∂S(∂S−∂X)(∂S−2∂X)(∂S−3∂X)(ω(X)φ(S)). -/
def outerKernel (ω φ : ℕ → ℝ → ℝ) (X S : ℝ) : ℝ :=
  ω 0 X * φ 4 S - 6*ω 1 X*φ 3 S + 11*ω 2 X*φ 2 S - 6*ω 3 X*φ 1 S

/-- The product of the three directional factors other than j. -/
def outerKernelPrimitive (ω φ : ℕ → ℝ → ℝ) (j : Fin 4) (X S : ℝ) : ℝ :=
  match j.val with
  | 0 => ω 0 X*φ 3 S - 6*ω 1 X*φ 2 S + 11*ω 2 X*φ 1 S - 6*ω 3 X*φ 0 S
  | 1 => ω 0 X*φ 3 S - 5*ω 1 X*φ 2 S + 6*ω 2 X*φ 1 S
  | 2 => ω 0 X*φ 3 S - 4*ω 1 X*φ 2 S + 3*ω 2 X*φ 1 S
  | _ => ω 0 X*φ 3 S - 3*ω 1 X*φ 2 S + 2*ω 2 X*φ 1 S

/-- Chain rule along the fixed progression line X=u−jS. -/
theorem outer_jet_product_derivative (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (k l : ℕ) (u j s : ℝ) :
    HasDerivAt (fun t => ω k (u-j*t)*φ l t)
      ((-j)*ω (k+1) (u-j*s)*φ l s + ω k (u-j*s)*φ (l+1) s) s := by
  have hline : HasDerivAt (fun t : ℝ => u-j*t) (-j) s := by
    convert (hasDerivAt_const s u).sub ((hasDerivAt_id s).const_mul j) using 1 <;> ring
  have h := ((hω k (u-j*s)).comp s hline).mul (hφ l s)
  convert h using 1 <;> simp only [Function.comp_def] <;> ring

/-- Each of the four primitives differentiates to the same W along its
own progression line. This establishes the actual algebraic cancellation
mechanism, not just a four-entry array with zero sums. -/
theorem outer_directional_derivative (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (u s : ℝ) (j : Fin 4) :
    HasDerivAt (fun t => outerKernelPrimitive ω φ j (u-(j.val : ℝ)*t) t)
      (outerKernel ω φ (u-(j.val : ℝ)*s) s) s := by
  let H := fun k l => outer_jet_product_derivative ω φ hω hφ k l u (j.val : ℝ) s
  fin_cases j
  · convert (((H 0 3).sub ((H 1 2).const_mul 6)).add ((H 2 1).const_mul 11)).sub
      ((H 3 0).const_mul 6) using 1 <;>
      simp [H, outerKernelPrimitive, outerKernel] <;> ring
  · convert ((H 0 3).sub ((H 1 2).const_mul 5)).add ((H 2 1).const_mul 6) using 1 <;>
      simp [H, outerKernelPrimitive, outerKernel] <;> ring
  · convert ((H 0 3).sub ((H 1 2).const_mul 4)).add ((H 2 1).const_mul 3) using 1 <;>
      simp [H, outerKernelPrimitive, outerKernel] <;> ring
  · convert ((H 0 3).sub ((H 1 2).const_mul 3)).add ((H 2 1).const_mul 2) using 1 <;>
      simp [H, outerKernelPrimitive, outerKernel] <;> ring

/-- Finite-window marginal cancellation from the fundamental theorem of
calculus. Both endpoints are in the region where all φ jets vanish. -/
theorem outer_directional_window_zero (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (u A B : ℝ) (j : Fin 4)
    (hA : ∀ k, φ k A = 0) (hB : ∀ k, φ k B = 0) :
    (∫ t in A..B, outerKernel ω φ (u-(j.val : ℝ)*t) t) = 0 := by
  have hcω (k : ℕ) : Continuous (ω k) := continuous_iff_continuousAt.mpr
    (fun x => (hω k x).continuousAt)
  have hcφ (k : ℕ) : Continuous (φ k) := continuous_iff_continuousAt.mpr
    (fun x => (hφ k x).continuousAt)
  have hi : IntervalIntegrable (fun t => outerKernel ω φ (u-(j.val : ℝ)*t) t)
      volume A B := by
    apply Continuous.intervalIntegrable
    unfold outerKernel
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt
    (fun t _ => outer_directional_derivative ω φ hω hφ u t j) hi]
  fin_cases j <;> simp [outerKernelPrimitive, hA, hB]

/-- The whole-line real marginal, using support and an ordinary integral
on a finite interval (no totalized nonintegrable integral). -/
theorem outer_directional_marginal (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (R : ℝ) (hR : 0 < R) (hs : ∀ k t, R ≤ |t| → φ k t = 0)
    (u : ℝ) (j : Fin 4) :
    Integrable (fun t => outerKernel ω φ (u-(j.val : ℝ)*t) t) ∧
      (∫ t, outerKernel ω φ (u-(j.val : ℝ)*t) t) = 0 := by
  let F : ℝ → ℝ := fun t => outerKernel ω φ (u-(j.val : ℝ)*t) t
  have hcω (k : ℕ) : Continuous (ω k) := continuous_iff_continuousAt.mpr
    (fun x => (hω k x).continuousAt)
  have hcφ (k : ℕ) : Continuous (φ k) := continuous_iff_continuousAt.mpr
    (fun x => (hφ k x).continuousAt)
  have hc : Continuous F := by unfold F outerKernel; fun_prop
  have hzero : ∀ t ∉ Ioc (-R) R, F t = 0 := by
    intro t ht
    have ha : R ≤ |t| := by
      by_contra! ha
      exact ht ⟨(abs_lt.mp ha).1, (abs_lt.mp ha).2.le⟩
    have hz (k : ℕ) : φ k t = 0 := hs k t ha
    simp [F, outerKernel, hz]
  have hI : IntegrableOn F (Ioc (-R) R) :=
    (hc.intervalIntegrable (-R) R).1
  have hind : (Ioc (-R) R).indicator F = F := by
    funext t
    by_cases ht : t ∈ Ioc (-R) R
    · exact indicator_of_mem ht _
    · rw [indicator_of_not_mem ht, hzero t ht]
  constructor
  · rw [← hind]
    exact hI.integrable_indicator measurableSet_Ioc
  · change (∫ t, F t) = 0
    rw [← hind, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (show -R ≤ R by linarith)]
    exact outer_directional_window_zero ω φ hω hφ u (-R) R j
      (fun k => hs k (-R) (by simp [abs_of_pos hR]))
      (fun k => hs k R (by simp [abs_of_pos hR]))

/-- Complex-valued admissibility condition (2) of the original paper. -/
theorem outer_kernel_zero_marginals (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (R : ℝ) (hR : 0 < R) (hs : ∀ k t, R ≤ |t| → φ k t = 0) :
    HasZeroProgressionMarginals (fun X S => (outerKernel ω φ X S : ℂ)) := by
  intro u j
  obtain ⟨hi, hz⟩ := outer_directional_marginal ω φ hω hφ R hR hs u j
  refine ⟨?_, ?_⟩
  · exact hi.ofReal
  · rw [integral_complex_ofReal, hz]
    simp

/-- Once the partition of unity and its first three differentiated
identities hold, spatial summation has no remaining cross terms.
The finite set represents all translates nonzero at X. -/
theorem outer_kernel_spatial_sum (ω φ : ℕ → ℝ → ℝ) (F : Finset ℤ)
    (X S : ℝ)
    (h0 : (∑ m ∈ F, ω 0 (X-(m : ℝ))) = 1)
    (h1 : (∑ m ∈ F, ω 1 (X-(m : ℝ))) = 0)
    (h2 : (∑ m ∈ F, ω 2 (X-(m : ℝ))) = 0)
    (h3 : (∑ m ∈ F, ω 3 (X-(m : ℝ))) = 0) :
    (∑ m ∈ F, outerKernel ω φ (X-(m : ℝ)) S) = φ 4 S := by
  calc
    _ = (∑ m ∈ F, ω 0 (X-(m : ℝ))) * φ 4 S -
        6*(∑ m ∈ F, ω 1 (X-(m : ℝ)))*φ 3 S +
        11*(∑ m ∈ F, ω 2 (X-(m : ℝ)))*φ 2 S -
        6*(∑ m ∈ F, ω 3 (X-(m : ℝ)))*φ 1 S := by
      simp only [outerKernel, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum]
    _ = _ := by simp [h0, h1, h2, h3]

end OpenAI086.Native
#print axioms OpenAI086.Native.outer_directional_derivative
#print axioms OpenAI086.Native.outer_kernel_zero_marginals
#print axioms OpenAI086.Native.outer_kernel_spatial_sum
