import OpenAI086.Native.DepthBound

/-! Exact infimum property, including the zero-denominator case. The
infinite-denominator case needs a positive infimum or a zero numerator;
we do not silently assume the maximal integral is finite. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

def CNBounds (c0 C0 q : ℝ) (N : ℕ) : Set ℝ≥0∞ :=
  {C | ∀ (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
    V41DepthRange S N → (∀ I ∈ S, V41Admissible L I c0 C0 (w I)) →
    V41CompactInputs q f → v41LocalSum L S w f ≤ C * v41MaximalIntegral q f}

theorem CNBounds_nonempty (c0 C0 q : ℝ) (B : ℝ≥0∞) (N : ℕ) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q) :
    (CNBounds c0 C0 q N).Nonempty := by
  refine ⟨B * (N : ℝ≥0∞), ?_⟩
  intro L S w f hd hw hf
  exact local_sum_depth_bound L S N c0 C0 q B hB hlocal hq hd w hw f hf

theorem CN_le_of_bound (c0 C0 q : ℝ) (N : ℕ) {C : ℝ≥0∞}
    (hC : C ∈ CNBounds c0 C0 q N) : v41CN c0 C0 q N ≤ C := by
  exact sInf_le hC

/-- Exact least-bound inequality whenever the denominator is finite. -/
theorem CN_spec_finite (c0 C0 q : ℝ) (B : ℝ≥0∞) (N : ℕ) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q)
    (L : V41Lattice) (S : Finset V41Cell) (w : V41Cell → ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (hd : V41DepthRange S N)
    (hw : ∀ I ∈ S, V41Admissible L I c0 C0 (w I)) (hf : V41CompactInputs q f)
    (ht : v41MaximalIntegral q f ≠ ⊤) :
    v41LocalSum L S w f ≤ v41CN c0 C0 q N * v41MaximalIntegral q f := by
  let d := v41MaximalIntegral q f
  change v41LocalSum L S w f ≤ v41CN c0 C0 q N * d
  by_cases hz : d = 0
  · have h := local_sum_depth_bound L S N c0 C0 q B hB hlocal hq hd w hw f hf
    change v41LocalSum L S w f ≤ _ * d at h
    simpa [hz] using h
  · have hb : v41LocalSum L S w f / d ≤ v41CN c0 C0 q N := by
      unfold v41CN
      apply le_sInf
      intro C hC
      exact (ENNReal.div_le_iff hz ht).2 (hC L S w f hd hw hf)
    exact (ENNReal.div_le_iff hz ht).1 hb

/-- For an infinite denominator, positivity of C_N (or vanishing of the
numerator) suffices. This exposes the only exceptional infimum case. -/
theorem CN_spec_of_pos (c0 C0 q : ℝ) (B : ℝ≥0∞) (N : ℕ) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q)
    (L : V41Lattice) (S : Finset V41Cell) (w : V41Cell → ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (hd : V41DepthRange S N)
    (hw : ∀ I ∈ S, V41Admissible L I c0 C0 (w I)) (hf : V41CompactInputs q f)
    (hpos : v41CN c0 C0 q N ≠ 0 ∨ v41LocalSum L S w f = 0) :
    v41LocalSum L S w f ≤ v41CN c0 C0 q N * v41MaximalIntegral q f := by
  by_cases ht : v41MaximalIntegral q f = ⊤
  · rcases hpos with h | h
    · rw [ht, ENNReal.mul_top h]
      exact le_top
    · rw [h]
      exact zero_le _
  · exact CN_spec_finite c0 C0 q B N hB hlocal hq L S w f hd hw hf ht

/-- Monotonicity in the depth range follows directly from the quantified
infimum, without assuming that the infimum is attained. -/
theorem CN_mono_depth (c0 C0 q : ℝ) {N M : ℕ} (hNM : N ≤ M) :
    v41CN c0 C0 q N ≤ v41CN c0 C0 q M := by
  unfold v41CN
  apply le_sInf
  intro C hC
  apply sInf_le
  intro L S w f hd hw hf
  obtain ⟨n, hn⟩ := hd
  have hd' : V41DepthRange S M := by
    refine ⟨n, ?_⟩
    intro I hI
    have hi := hn I hI
    constructor
    · exact hi.1
    · omega
  exact hC L S w f hd' hw hf

end OpenAI086.Native
#print axioms OpenAI086.Native.CNBounds_nonempty
#print axioms OpenAI086.Native.CN_le_of_bound
#print axioms OpenAI086.Native.CN_spec_finite
#print axioms OpenAI086.Native.CN_spec_of_pos
#print axioms OpenAI086.Native.CN_mono_depth
