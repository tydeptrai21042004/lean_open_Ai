import OpenAI086.Section09_SparseCounting.SlabOutputCount
import OpenAI086.Section09_SparseCounting.GrowthIntegration

/-! V202: explicit common numerical reserves for the actual neighborhoods
in pp.83–86. The scale order and factor-gap still have to be obtained
from the actual four-range partition of each future combination. -/
namespace OpenAI086

noncomputable def v202Dim (d : ℕ) : ℝ := ((d:ℝ)+1)^2
noncomputable def v202N (B : ℝ) : ℤ := Int.ceil (32*B)
noncomputable def v202K (h ν R : ℝ) : ℤ := v200Width h (16*ν*R)

theorem v202_N_bounds (B : ℝ) (hB : 1 ≤ B) :
    0 ≤ v202N B ∧ 32*B ≤ (v202N B:ℝ) ∧ (v202N B:ℝ) ≤ 33*B := by
  have hlo := Int.le_ceil (32*B)
  have hhi := Int.ceil_lt_add_one (32*B)
  have h0 : 0 ≤ (v202N B:ℝ) := by unfold v202N; linarith only [hlo,hB]
  refine ⟨by exact_mod_cast h0, ?_, ?_⟩
  · exact hlo
  · unfold v202N; linarith only [hhi,hB]

theorem v202_K_bounds (h ν R : ℝ) (hh : 0 < h) (hν : 1 ≤ ν) (hR : 0 < R)
    (hsmall : h ≤ ν*R) :
    0 ≤ v202K h ν R ∧ 16*ν*R ≤ h*(v202K h ν R:ℝ) ∧
      h*(v202K h ν R:ℝ) ≤ 17*ν*R := by
  have hν0 : 0 ≤ ν := by linarith
  obtain ⟨h0,hlo,hhi⟩ := v200_width_bounds h (16*ν*R) hh (by positivity)
  exact ⟨h0,hlo,by unfold v202K; linarith only [hhi,hsmall]⟩

/-- Covers use U(2H), whereas collisions use U(4H). The latter
bound is sufficient for either application. -/
theorem v202_double_box_bounds (d : ℕ) (B h ν R Rf : ℝ) (H : ℕ)
    (hB : 1 ≤ B) (hh : 0 < h) (hν : 1 ≤ ν) (hR : 0 < R)
    (hsmall : h ≤ ν*R) (hRf : R ≤ Rf) (hH : H ≤ 100*(d+1)^2) :
    (((4*(H:ℤ))*v202N B:ℤ):ℝ) ≤ 13200*v202Dim d*B ∧
    h*(((4*(H:ℤ))*v202K h ν R:ℤ):ℝ) ≤ 6800*v202Dim d*ν*Rf := by
  have hD : 0 ≤ v202Dim d := by unfold v202Dim; positivity
  have hν0 : 0 ≤ ν := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hH' : (H:ℝ) ≤ 100*v202Dim d := by
    unfold v202Dim
    exact_mod_cast hH
  have hN := (v202_N_bounds B hB).2.2
  obtain ⟨hK0,_,hK⟩ := v202_K_bounds h ν R hh hν hR hsmall
  have hN0 : 0 ≤ (v202N B:ℝ) := by exact_mod_cast (v202_N_bounds B hB).1
  have hK0' : 0 ≤ (v202K h ν R:ℝ) := by exact_mod_cast hK0
  have hK' : 0 ≤ h*(v202K h ν R:ℝ) := mul_nonneg hh.le hK0'
  constructor
  · push_cast
    have hc := mul_le_mul hH' hN (by positivity : 0 ≤ (v202N B:ℝ)) (by positivity : 0 ≤ 100*v202Dim d)
    nlinarith only [hc]
  · push_cast
    have hwidth : h*(v202K h ν R:ℝ) ≤ 17*ν*Rf := hK.trans
      (mul_le_mul_of_nonneg_left hRf (by positivity))
    have hc := mul_le_mul hH' hwidth hK' (by positivity : 0 ≤ 100*v202Dim d)
    nlinarith only [hc]

/-- Shared constants for both the local slab theorem and output counting.
R# is the largest second-range radius; Rf bounds every future width.
The constant 2,000,000 is deliberately nonoptimal. -/
theorem v202_shared_reserves {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (HD : V116SparseHypotheses D Cres gap) (hC : 2000000 ≤ Cres)
    (R Rf : ℝ) (hR : 0 < R) (hRf : 0 ≤ Rf) (hf : Rf ≤ R) :
    let A := 13200*v202Dim d*D.B
    let E := 6800*v202Dim d*D.ν*Rf
    let W := 2*D.ν*R
    0 ≤ A ∧ 0 ≤ E ∧ 0 ≤ D.Sig ∧
    6*A ≤ D.Q ∧ 54*A+144*D.B ≤ D.Q ∧
    2*(36*A+36*(2*D.B))+6*A ≤ D.Q ∧
    2*(W+6*E)+E ≤ D.Sig*R := by
  dsimp
  have hd : 1 ≤ v202Dim d := by unfold v202Dim; nlinarith [show 0 ≤ (d:ℝ) by positivity]
  have hD0 : 0 ≤ v202Dim d := by linarith
  have hb := HD.B_ge
  have hv := HD.nu_ge
  have hB0 : 0 ≤ D.B := by linarith
  have hv0 : 0 ≤ D.ν := by linarith
  have hq : 2000000*v202Dim d*D.B ≤ D.Q := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ v202Dim d))
      (by linarith : 0 ≤ D.B)).trans HD.shift_reserve
  have hSig : 2000000*v202Dim d*D.ν ≤ D.Sig := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ v202Dim d))
      (by linarith : 0 ≤ D.ν)).trans HD.separation_reserve
  have hb' : D.B ≤ v202Dim d*D.B := by nlinarith only [mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ D.B)]
  have hSig' := mul_le_mul_of_nonneg_right hSig hR.le
  have hv' : D.ν*R ≤ v202Dim d*D.ν*R := by
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ D.ν)) hR.le]
  have hE := mul_le_mul_of_nonneg_left hf (show 0 ≤ 6800*v202Dim d*D.ν by positivity)
  refine ⟨by positivity,by positivity,by linarith [show 0 ≤ 2000000*v202Dim d*D.ν by positivity],?_,?_,?_,?_⟩ <;>
    nlinarith only [hq,hSig',hb',hv',hE,show 0 ≤ v202Dim d*D.B by positivity,
      show 0 ≤ v202Dim d*D.ν*R by positivity]

noncomputable def v202Gamma {d : ℕ} (D : V116ProgressionData d) : ℝ :=
  1000000*v202Dim d*D.ν/D.μ

/-- If the future radii lie below a selected translator by Gamma,
the doubled scalar box error is below the one-tenth annular margin. -/
theorem v202_scalar_gap {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (HD : V116SparseHypotheses D Cres gap) (R Rf : ℝ) (hR : 0 < R)
    (hRf : 0 ≤ Rf) (hg : v202Gamma D*Rf ≤ R) :
    0 < v202Gamma D ∧ 30*D.ν ≤ D.μ*v202Gamma D ∧
      9*(6800*v202Dim d*D.ν*Rf) ≤ D.μ*R/10 := by
  have hD : 1 ≤ v202Dim d := by unfold v202Dim; nlinarith [show 0 ≤ (d:ℝ) by positivity]
  have hD0 : 0 ≤ v202Dim d := by linarith
  have hν := HD.nu_ge
  have hν0 : 0 ≤ D.ν := by linarith
  have hμ := HD.mu_pos
  have hG : D.μ*v202Gamma D = 1000000*v202Dim d*D.ν := by
    unfold v202Gamma
    field_simp [hμ.ne']
  have hg' := mul_le_mul_of_nonneg_left hg hμ.le
  have hg'' : 1000000*v202Dim d*D.ν*Rf ≤ D.μ*R := by
    rw [← hG]; nlinarith only [hg']
  refine ⟨by unfold v202Gamma; positivity, ?_, ?_⟩
  · rw [hG]
    nlinarith only [mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ D.ν),hν]
  · nlinarith only [hg'',show 0 ≤ v202Dim d*D.ν*Rf by positivity]

/-- A large enough intermediate range gives the actual factor gap;
this uses the number of occupied bins, not the total depth. -/
theorem v202_gap_from_middle {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (HD : V116SparseHypotheses D Cres gap) (S : Finset ℤ) (s t : ℤ) (k : ℕ)
    (hst : t < s) (hm : ∀ u ∈ S, t < u ∧ u < s) (hk : k ≤ S.card+1)
    (hΓ : v202Gamma D ≤ (2:ℝ)^k) :
    v202Gamma D*D.radius t ≤ D.radius s := by
  have hn := v149_middle_gap S s t hm hst
  have hk' : (k:ℤ) ≤ s-t := by exact le_trans (by exact_mod_cast hk) hn
  have hr : 0 ≤ D.radius t := by unfold V116ProgressionData.radius; have h := HD.radius_pos; positivity
  exact (mul_le_mul_of_nonneg_right hΓ hr).trans (v149_radius_gap D s t k HD.radius_pos hk')

end OpenAI086
