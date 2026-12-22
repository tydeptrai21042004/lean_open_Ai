import OpenAI086.Compat
import OpenAI086.Section09_SparseCounting.GridDifferenceCovers

/-! V149: actual separated integer scale selection and quantitative
annular margins for the four-range argument. -/
namespace OpenAI086

/-- Thin an arbitrary finite set of occupied dyadic scales. The selected
indices differ by more than k and the lost factor is at most 2k+1. -/
theorem v149_thin_scales (S : Finset ℤ) (k : ℕ) :
    ∃ P : Finset ℤ, P ⊆ S ∧
      (∀ s ∈ P, ∀ t ∈ P, s ≠ t → (k:ℤ) < |s-t|) ∧
      S.card ≤ P.card*(2*k+1) := by
  classical
  let near : ℤ → ℤ → Prop := fun s t => |s-t| ≤ (k:ℤ)
  obtain ⟨P,hsub,hsep,hcov⟩ := v118_finite_packing S near
    (fun x => by simp [near]) (fun x y h => by
      change |y-x| ≤ (k:ℤ)
      rw [abs_sub_comm]
      exact h)
  let I := fun t : ℤ => Finset.Icc (t-(k:ℤ)) (t+(k:ℤ))
  have hS : S ⊆ P.biUnion I := by
    intro s hs
    obtain ⟨t,ht,hst⟩ := hcov s hs
    refine Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_Icc.mpr ?_⟩
    have hh := abs_le.mp (show |s-t| ≤ (k:ℤ) from hst)
    omega
  have hI (t : ℤ) : (I t).card=2*k+1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  refine ⟨P,hsub,fun s hs t ht hne => lt_of_not_ge (hsep s hs t ht hne),?_⟩
  calc
    S.card ≤ (P.biUnion I).card := Finset.card_le_card hS
    _ ≤ ∑ t ∈ P, (I t).card := Finset.card_biUnion_le
    _ = _ := by simp [hI]

/-- Integer-scale spacing controls actual reciprocal scales, uniformly
in the real starting scale. The index difference is not a bound on the
number of spatial scales. -/
theorem v149_radius_gap {d : ℕ} (D : V116ProgressionData d) (s t : ℤ) (k : ℕ)
    (h0 : 0 < D.R0) (hst : (k:ℤ) ≤ s-t) :
    (2:ℝ)^k * D.radius t ≤ D.radius s := by
  let n : ℕ := (s-t-(k:ℤ)).toNat
  have he : (n:ℤ) = s-t-(k:ℤ) := Int.toNat_of_nonneg (by omega)
  have hs : s=t+(k:ℤ)+(n:ℤ) := by omega
  have hn : 1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; linarith
  unfold V116ProgressionData.radius
  rw [hs,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_natCast]
  have hp : 0 ≤ D.R0*(2:ℝ)^t*(2:ℝ)^k := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hn hp]

/-- The intermediate range forces a large integer index gap when all of
its distinct indices lie strictly between two chosen indices. -/
theorem v149_middle_gap (C : Finset ℤ) (s t : ℤ)
    (hC : ∀ u ∈ C, t < u ∧ u < s) (h : t < s) :
    (C.card:ℤ)+1 ≤ s-t := by
  classical
  have hs : C ⊆ Finset.Icc (t+1) (s-1) := by
    intro u hu
    exact Finset.mem_Icc.mpr (by have hh := hC u hu; omega)
  have hc := Finset.card_le_card hs
  rw [Int.card_Icc] at hc
  omega

/-- The dominance needed for the annular difference follows directly
from the three smaller radii and a factor-Gamma margin. -/
theorem v149_small_residuals (μ ν R r1 r2 r3 Γ a b c : ℝ)
    (hμ : 0 < μ) (hν : 0 ≤ ν) (hR : 0 < R) (hΓ : 0 < Γ)
    (hlarge : 30*ν ≤ μ*Γ)
    (hr1 : Γ*r1 ≤ R) (hr2 : Γ*r2 ≤ R) (hr3 : Γ*r3 ≤ R)
    (ha : |a| ≤ ν*r1) (hb : |b| ≤ ν*r2) (hc : |c| ≤ ν*r3) :
    |a|+|b|+|c| ≤ μ*R/10 := by
  apply (mul_le_mul_right hΓ).mp
  have h1 := mul_le_mul_of_nonneg_left hr1 hν
  have h2 := mul_le_mul_of_nonneg_left hr2 hν
  have h3 := mul_le_mul_of_nonneg_left hr3 hν
  have h4 := mul_le_mul_of_nonneg_right hlarge hR.le
  have h5 := mul_le_mul_of_nonneg_right ha hΓ.le
  have h6 := mul_le_mul_of_nonneg_right hb hΓ.le
  have h7 := mul_le_mul_of_nonneg_right hc hΓ.le
  nlinarith only [h1,h2,h3,h4,h5,h6,h7]

/-- The relaxed gap with factor 50 still excludes the collisions in the
paper. No appeal to the original factor-1000 hypothesis after rounding. -/
theorem v149_relaxed_gap_excludes {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres 50) (s : ℤ) (hs : s ∈ D.scales)
    (hocc : (D.tuples s).Nonempty) (n : Fin d → ℤ) (hn : v116ShiftBound n D.Q)
    (res err : ℝ) (hlo : 9*D.μ*D.radius s/10 ≤ |res|)
    (hhi : |res| ≤ 2*D.ν*D.radius s) (herr : |err| ≤ D.μ*D.radius s/10)
    (he : res=v116Shift n D.zeta+err) : False := by
  have hr : 0 < D.radius s := by unfold V116ProgressionData.radius; have h := H.radius_pos; positivity
  have h1 : |res| ≤ |v116Shift n D.zeta|+|err| := by rw [he]; exact abs_add_le _ _
  have h2 : |v116Shift n D.zeta| ≤ |res|+|err| := by
    rw [show v116Shift n D.zeta=res-err by linarith]
    exact v24_abs_sub_le _ _
  apply H.pure_shift_gap s hs hocc n hn
  constructor <;> nlinarith only [hlo,hhi,herr,h1,h2,mul_pos H.mu_pos hr,
    mul_nonneg (sub_nonneg.mpr (H.mu_le.trans H.nu_ge)) hr.le]

end OpenAI086
