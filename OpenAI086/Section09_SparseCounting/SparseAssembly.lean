import OpenAI086.Section09_SparseCounting.SlabSeparation
import OpenAI086.Versioned.PaperV53SparseExponent

/-! V122: quantitative end of Lemma 9.1.  A normalized geometric
mass estimate is still an explicit premise. The complete theorem is
NOT asserted. The code connects that premise to actual sparse tuple
counts and the original positive-power exponent. -/
namespace OpenAI086

/-- The last-range and translator lower bounds and the slab upper bound
imply the paper's tenth-power estimate. All constants are explicit. -/
theorem v122_combination_tenth_power (ρ δ ell L K M c C q F : ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hell : 0 < ell) (hL : 0 < L)
    (hK : 0 ≤ K) (hM : 0 < M) (hc : 0 < c) (hC : 0 ≤ C)
    (hq : c*ρ/(δ*ell) ≤ q) (hF : c*ρ*M^2/L ≤ F)
    (hslab : q*F ≤ C*K^7*(L/ρ)^8*M^2) :
    ρ^10 ≤ (C/c^2)*δ*ell*K^7*L^9 := by
  have hprod : (c*ρ/(δ*ell))*(c*ρ*M^2/L) ≤ q*F :=
    mul_le_mul hq hF (by positivity) (by linarith [show 0 ≤ c*ρ/(δ*ell) by positivity])
  have h := hprod.trans hslab
  have hfac : 0 < δ*ell*L*ρ^8/M^2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right h hfac.le
  have hleft : (c*ρ/(δ*ell))*(c*ρ*M^2/L)*(δ*ell*L*ρ^8/M^2) = c^2*ρ^10 := by
    field_simp
    <;> ring
  have hright : C*K^7*(L/ρ)^8*M^2*(δ*ell*L*ρ^8/M^2) = C*δ*ell*K^7*L^9 := by
    field_simp
    <;> ring
  rw [hleft,hright] at hmul
  have hh : ρ^10 ≤ C*δ*ell*K^7*L^9/c^2 := by
    apply (le_div_iff₀ (show 0 < c^2 by positivity)).mpr
    simpa [mul_comm] using hmul
  calc
    _ ≤ C*δ*ell*K^7*L^9/c^2 := hh
    _ = _ := by ring

/-- The logarithmic factor really is at least one for the actual data. -/
theorem v122_sparse_log_ge_one {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres) : 1 ≤ v116SparseLog D := by
  unfold v116SparseLog
  have harg : 1 ≤ 2+((d:ℝ)+1)^2*D.ν/D.μ := by
    have hn : 0 ≤ ((d:ℝ)+1)^2*D.ν/D.μ := by
      have hν := H.nu_ge
      positivity
    linarith
  have hh := div_nonneg (Real.log_nonneg harg) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith

/-- Normalize the actual sparse mass, apply the existing exact exponent
optimization, and restore M². This covers both small and large density,
provided the geometric inequality on p.87 has been proved uniformly. -/
theorem v122_actual_sparse_from_geometry {d : ℕ} (D : V116ProgressionData d)
    (Cres C δ0 : ℝ) (H : V116SparseHypotheses D Cres)
    (hC : 0 ≤ C) (hcut : 0 < δ0) (hcut1 : δ0 ≤ 1)
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hgeometry : δ ≤ δ0 → let α := δ^(1/1040:ℝ); let κ := α*α;
      (∑ s ∈ v117SparseScales D δ, (D.count s:ℝ))/D.M^2 ≤
        C*(D.L*κ/α + Real.sqrt (D.L*α) + v116SparseLog D*D.L^29*
          α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ))) :
    (∑ s ∈ v117SparseScales D δ, (D.count s:ℝ)) ≤
      max (3*C) (δ0^(-1/2080:ℝ))*v116SparseLog D*D.L^29*δ^(1/2080:ℝ)*D.M^2 := by
  have hM : 0 < D.M := by linarith [H.M_ge]
  have hMs : 0 < D.M^2 := by positivity
  let mass := ∑ s ∈ v117SparseScales D δ, (D.count s:ℝ)
  have ht : mass/D.M^2 ≤ D.L := by
    apply (div_le_iff₀ hMs).mpr
    exact v117_sparse_total_mass D Cres H δ i j hi hj hij
  have h := v53_sparse_all_density δ δ0 D.L (v116SparseLog D) C (mass/D.M^2)
    hd hd1 hcut hcut1 H.L_ge (v122_sparse_log_ge_one D Cres H) hC ht hgeometry
  exact (div_le_iff₀ hMs).mp h

end OpenAI086
