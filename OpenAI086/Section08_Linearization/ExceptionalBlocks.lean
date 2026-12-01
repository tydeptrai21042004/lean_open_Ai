import OpenAI086.Section03_Compression.HeightBins

/-! V114: first assertion of Lemma 8.2, using the actual height-value
set of Lemma 3.5. This is the exceptional-block count, not the second
assertion about the tiny rational space. The block starts are K*j.
The arbitrary base-scale offset is included in the packet centers. -/
noncomputable section
namespace OpenAI086
open scoped BigOperators

/-- An exceptional block on the K-spaced schedule in the paper's log
coordinates (p. 67, proof of Lemma 8.2). Zero values are excluded by
the height predicate, as required by the tiny alternative. -/
def v114ExceptionalBlock (d B : ℕ) (ξ : Fin d → ℝ)
    (R K τ : ℝ) (j : ℤ) : Prop :=
  ∃ v, v34HeightValue d B ξ v ∧
    K*(j:ℝ)-2*K-τ < Real.log v/Real.log 2+R ∧
    Real.log v/Real.log 2+R < K*(j:ℝ)+K+τ

/-- A whole packet contributes at most five K-spaced starts if its
width plus twice the gap log is at most K. The proof uses the packet
cover, not a hypothetical dimension-free annulus bound. The actual Lemma 3.5(2)
already has a dimension-dependent multiplier. -/
theorem v114_exceptional_block_count (d B : ℕ) (ξ : Fin d → ℝ)
    (R K τ : ℝ) (hK : 0 < K) (hτ : 0 ≤ τ)
    (hgap : 2*v34Width d B+2*τ ≤ K)
    (S : Finset ℤ) (hS : ∀ j ∈ S, v114ExceptionalBlock d B ξ R K τ j) :
    (S.card:ℝ) ≤ 5*(d:ℝ) := by
  obtain ⟨P,hP,hcover⟩ := v34_height_log_cover d B ξ
  let W := v34Width d B
  let lo (p : ℝ) := (p-W+R-K-τ)/K
  let hi (p : ℝ) := (p+W+R+2*K+τ)/K
  have hW : 0 ≤ W := v34_width_nonneg d B
  have hab (p : ℝ) : lo p ≤ hi p := by
    apply div_le_div_of_nonneg_right _ hK.le
    linarith
  have hwidth (p : ℝ) : hi p-lo p ≤ 4 := by
    dsimp [hi,lo]
    rw [← sub_div]
    apply (div_le_iff₀ hK).mpr
    dsimp [W] at *
    linarith
  have hs : ∀ j ∈ S, ∃ p ∈ P, lo p ≤ (j:ℝ) ∧ (j:ℝ) ≤ hi p := by
    intro j hj
    obtain ⟨v,hv,hl,hu⟩ := hS j hj
    obtain ⟨p,hp,hclose⟩ := hcover v hv
    rw [abs_le] at hclose
    refine ⟨p,hp,?_,?_⟩
    · apply (div_le_iff₀ hK).mpr
      dsimp [lo,W]
      rw [mul_comm (j:ℝ) K]
      linarith [hclose.1]
    · apply (le_div_iff₀ hK).mpr
      dsimp [hi,W]
      rw [mul_comm (j:ℝ) K]
      linarith [hclose.2]
  have h := v31_corrected_packet_count P lo hi 4 0 S (by norm_num) (by norm_num)
    (fun p _ => hab p) (fun p _ => by simpa using hwidth p) hs
  have hd : (P.card:ℝ) ≤ d := by exact_mod_cast hP
  calc
    _ ≤ (P.card:ℝ)*5 := by simpa using h
    _ ≤ (d:ℝ)*5 := mul_le_mul_of_nonneg_right hd (by norm_num)
    _ = _ := by ring

/-- Sufficient condition expressed entirely in terms of the polynomial
height budget; this is the form needed for parameter selection. -/
theorem v114_exceptional_block_count_explicit (d B : ℕ) (ξ : Fin d → ℝ)
    (hd : 1 ≤ d) (hB : 2 ≤ B) (R K τ : ℝ) (hK : 0 < K) (hτ : 0 ≤ τ)
    (hgap : 2*v114WidthBudget d B+2*τ ≤ K)
    (S : Finset ℤ) (hS : ∀ j ∈ S, v114ExceptionalBlock d B ξ R K τ j) :
    (S.card:ℝ) ≤ 5*(d:ℝ) := by
  apply v114_exceptional_block_count d B ξ R K τ hK hτ _ S hS
  have hw : v34Width d B ≤ v114WidthBudget d B := v35_height_width_bound d B hd hB
  linarith

end OpenAI086
