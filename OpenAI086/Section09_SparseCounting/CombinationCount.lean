import OpenAI086.Section09_SparseCounting.RoleGrowth

/-! V202: combine actual slab construction, membership of translated
last-range tuples, and indexed output counting with common reserves.
This is a local theorem on one future combination; global construction
of the ranges and their growth witnesses is still an explicit obligation. -/
namespace OpenAI086

/-- The paper's tenth-root step, with K_1^7 (not K^17).
Use rpow monotonicity to avoid any unstated uniformity in the constant. -/
theorem v202_tenth_to_linear (ρ δ ell L K C : ℝ)
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hell : 1 ≤ ell) (hL : 1 ≤ L)
    (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hm : ρ^10 ≤ C*δ*ell*K^7*L^9) :
    ρ ≤ C*ell*K*L*δ^(1/10:ℝ) := by
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x^10)^(1/10:ℝ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hC0 : 0 ≤ C := by linarith
  have he0 : 0 ≤ ell := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hA : 0 ≤ C*ell*K*L := by positivity
  have hδroot : (δ^(1/10:ℝ))^10 = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    norm_num
  have hC10 : C ≤ C^10 := by
    calc
      C = C*1 := by ring
      _ ≤ C*C^9 := mul_le_mul_of_nonneg_left (one_le_pow₀ hC) (by positivity)
      _ = _ := by ring
  have he10 : ell ≤ ell^10 := by
    calc
      ell = ell*1 := by ring
      _ ≤ ell*ell^9 := mul_le_mul_of_nonneg_left (one_le_pow₀ hell) (by positivity)
      _ = _ := by ring
  have hK10 : K^7 ≤ K^10 := by
    calc
      K^7 = K^7*1 := by ring
      _ ≤ K^7*K^3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK) (by positivity)
      _ = _ := by ring
  have hL10 : L^9 ≤ L^10 := by
    calc
      L^9 = L^9*1 := by ring
      _ ≤ L^9*L := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  have hprod : C*δ*ell*K^7*L^9 ≤ (C*ell*K*L*δ^(1/10:ℝ))^10 := by
    calc
      _ = (C*ell)*(K^7*L^9)*δ := by ring
      _ ≤ (C^10*ell^10)*(K^10*L^10)*δ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hC10 he10 (by positivity) (by positivity))
            (mul_le_mul hK10 hL10 (by positivity) (by positivity)) (by positivity) (by positivity)) hδ.le
      _ = _ := by simp only [mul_pow,hδroot]; ring
  have h := Real.rpow_le_rpow (show 0 ≤ ρ^10 by positivity) (hm.trans hprod) (by norm_num : 0 ≤ (1/10:ℝ))
  rw [hpow ρ hρ,hpow _ (by positivity)] at h
  exact h

/-- Actual local output count. Growth witnesses can be obtained using
v202_role_growth; this theorem no longer assumes the slab size or the
injective assignment of outputs to boxes. -/
theorem v202_count_actual_combination {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (HD : V116SparseHypotheses D Cres 50) (hC : 2000000 ≤ Cres)
    (i j k l : V116Role) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hT : ({i,j,k}:Finset V116Role) ⊆ D.core) (hl : l ∉ ({i,j,k}:Finset V116Role))
    (U S : Finset ℤ) (F : Finset V116Tuple) (a : ℤ → V116Tuple) (scale : V116Tuple → ℤ)
    (hU : U ⊆ D.scales) (hS : S ⊆ D.scales) (hSn : S.Nonempty)
    (ha : ∀ s ∈ S, a s ∈ D.tuples s)
    (hfs : ∀ f ∈ F, scale f ∈ D.scales) (hf : ∀ f ∈ F, f ∈ D.tuples (scale f))
    (R Rf h ρ r c0 : ℝ) (hR : 0 < R) (hRf : 0 < Rf) (hfR : Rf ≤ R)
    (hh : 0 ≤ h) (hρ : 0 < ρ) (hr : 0 ≤ r) (hc0 : 0 < c0)
    (hanchor : ∀ s ∈ U, R ≤ D.radius s)
    (hupperS : ∀ s ∈ S, D.radius s ≤ R) (hupperF : ∀ f ∈ F, D.radius (scale f) ≤ R)
    (hlowerF : ∀ f ∈ F, Rf ≤ D.radius (scale f))
    (hgap : ∀ s ∈ S, ∀ t ∈ S, t < s → v202Gamma D*D.radius t ≤ D.radius s)
    (hsmall : ∀ s ∈ S, ∀ f ∈ F, v202Gamma D*D.radius (scale f) ≤ D.radius s)
    (hfuture : ∀ s ∈ S, v202Gamma D*Rf ≤ D.radius s)
    (N K J : V116Role → ℤ)
    (hN : ∀ u, 0 ≤ N u) (hK : ∀ u, 0 ≤ K u) (hJ : ∀ u, 0 ≤ J u)
    (hn : ∀ u ∈ ({i,j,k}:Finset V116Role), (((J u+J u)*N u:ℤ):ℝ) ≤ 13200*v202Dim d*D.B)
    (hk : ∀ u ∈ ({i,j,k}:Finset V116Role), h*(((J u+J u)*K u:ℤ):ℝ) ≤ 6800*v202Dim d*D.ν*Rf)
    (B1 B2 B3 P1 P2 X Y : Finset ℝ)
    (hmemS : ∀ s ∈ S, a s i ∈ B1 ∧ a s j ∈ B2 ∧ a s k ∈ B3)
    (hmemF : ∀ f ∈ F, f i ∈ B1 ∧ f j ∈ B2 ∧ f k ∈ B3)
    (hP1 : (P1.card:ℝ) ≤ r^2*D.M) (hP2 : (P2.card:ℝ) ≤ r^2*D.M)
    (hC1 : v120IterSum B1 2 ⊆ v120Sumset P1 (v127PaperU D.zeta h (N i) (K i) (J i)))
    (hC2 : v120IterSum B2 2 ⊆ v120Sumset P2 (v127PaperU D.zeta h (N j) (K j) (J j)))
    (hX : X.Nonempty) (hY : Y ⊆ X) (hYM : (X.card:ℝ) ≤ D.M*(Y.card:ℝ))
    (hYdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ v127PaperU D.zeta h (N k) (K k) (J k))
    (hg : ((v120Sumset X ((v120IterSum B3 3).image Neg.neg)).card:ℝ) ≤ r^3*(X.card:ℝ))
    (hAB : v136Anchors D U k ⊆ B3)
    (hcount : c0*ρ*D.M/D.L ≤ ((v136Anchors D U k).card:ℝ)) :
    (S.card:ℝ)*(F.card:ℝ) ≤ r^7*(D.L/(c0*ρ))*D.M^2 := by
  classical
  let T : Finset V116Role := {i,j,k}
  let A := 13200*v202Dim d*D.B
  let E := 6800*v202Dim d*D.ν*Rf
  let W := 2*D.ν*R
  have hi : i ∈ T := by simp [T]
  have hj : j ∈ T := by simp [T]
  have hk' : k ∈ T := by simp [T]
  have hi' : i ∈ D.core := hT hi
  have hj' : j ∈ D.core := hT hj
  have hk'' : k ∈ D.core := hT hk'
  have hcoeff (u : V116Role) : |(u.val:ℤ)-(l.val:ℤ)| ≤ 3 := by
    exact_mod_cast v201_role_coeff_bound u l
  have hkl : k ≠ l := fun e => hl (e ▸ hk')
  have hc : (k.val:ℤ)-(l.val:ℤ) ≠ 0 := by
    intro hz
    apply hkl
    apply Fin.ext
    omega
  obtain ⟨hA,hE,hSig,hQ1,hQ2,hQ3,herr⟩ := v202_shared_reserves D Cres 50 HD hC R Rf hR hRf.le hfR
  have hns (u : V116Role) (hu : u ∈ T) : ((J u*N u:ℤ):ℝ) ≤ A := by
    have hm := hn u hu
    change (((J u+J u)*N u:ℤ):ℝ) ≤ A at hm
    push_cast at hm ⊢
    have h0 : 0 ≤ (J u:ℝ)*(N u:ℝ) := mul_nonneg (by exact_mod_cast hJ u) (by exact_mod_cast hN u)
    nlinarith only [hm,h0]
  have hks (u : V116Role) (hu : u ∈ T) : h*((J u*K u:ℤ):ℝ) ≤ E := by
    have hm := hk u hu
    change h*(((J u+J u)*K u:ℤ):ℝ) ≤ E at hm
    push_cast at hm ⊢
    have h0 : 0 ≤ h*(J u:ℝ)*(K u:ℝ) := mul_nonneg (mul_nonneg hh (by exact_mod_cast hJ u)) (by exact_mod_cast hK u)
    nlinarith only [hm,h0]
  obtain ⟨C,hcard,hcov⟩ := v201_actual_slab_cover D Cres 50 HD U hU k hk'' R h hanchor hSig hh
    ((i.val:ℤ)-(l.val:ℤ)) ((j.val:ℤ)-(l.val:ℤ)) ((k.val:ℤ)-(l.val:ℤ)) (hcoeff i) (hcoeff j) hc (hcoeff k)
    B1 B2 B3 P1 P2 X Y (2*D.B) W r ρ c0 A E (by linarith [HD.B_ge]) hA hr hρ hc0
    (N i) (K i) (J i) (N j) (K j) (J j) (N k) (K k) (J k) (hJ k) (hN k) (hK k)
    (hns i hi) (hns j hj) (hns k hk') (hks i hi) (hks j hj) (hks k hk') hQ3 herr
    hP1 hP2 hC1 hC2 hX hY hYM hYdiff hg hAB hcount
  have hcover : ∀ s ∈ S, ∀ f ∈ F, ∃ p ∈ C,
      v201Fits D i j k h N K J (v201Output i j k (a s) f) p := by
    intro s hs f hfm
    obtain ⟨h1,h2,h3⟩ := hmemS s hs
    obtain ⟨h4,h5,h6⟩ := hmemF f hfm
    exact hcov _ (v201_output_mem_slab D Cres 50 HD i j k l hij hik hjk hT hl s (scale f)
      (hS hs) (hfs f hfm) (a s) f (ha s hs) (hf f hfm) B1 B2 B3 h1 h2 h3 h4 h5 h6
      R (hupperS s hs) (hupperF f hfm))
  have hRpos (s : ℤ) : 0 < D.radius s := by
    unfold V116ProgressionData.radius
    have h := HD.radius_pos
    positivity
  obtain ⟨s0,hs0⟩ := hSn
  obtain ⟨hΓ,hΓlarge,_⟩ := v202_scalar_gap D Cres 50 HD (D.radius s0) Rf (hRpos s0) hRf.le (hfuture s0 hs0)
  have hscalar : ∀ s ∈ S, 9*E ≤ D.μ*D.radius s/10 := by
    intro s hs
    exact (v202_scalar_gap D Cres 50 HD (D.radius s) Rf (hRpos s) hRf.le (hfuture s hs)).2.2
  obtain ⟨_,_,_,_,_,_,herrf⟩ := v202_shared_reserves D Cres 50 HD hC Rf Rf hRf hRf.le le_rfl
  have hEf : E ≤ D.Sig*Rf := by
    change 2*(2*D.ν*Rf+6*E)+E ≤ D.Sig*Rf at herrf
    nlinarith only [herrf,hE,show 0 ≤ D.ν*Rf by have h := HD.nu_ge; positivity]
  have hsame : ∀ f ∈ F, ∀ g ∈ F, E ≤ D.Sig*max (D.radius (scale f)) (D.radius (scale g)) := by
    intro f hfm g hgm
    exact hEf.trans (mul_le_mul_of_nonneg_left ((hlowerF f hfm).trans (le_max_left _ _)) hSig)
  have hcnt := v201_indexed_output_count D Cres HD i j k l hij hik hjk hT hl S F a scale hS ha hfs hf
    h N K J (v202Gamma D) A E hh hΓ hA hE hΓlarge hn hk hQ1 hQ2 hsame hscalar hgap hsmall C hcover
  exact (show (S.card:ℝ)*(F.card:ℝ) ≤ C.card by exact_mod_cast hcnt).trans hcard

/-- Substitute the actual common growth budget r=16 K1 L/ρ and the
anchor constant 1/8 into the local slab estimate. -/
theorem v202_linear_from_count (ρ δ ell L K M c q F : ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hell : 1 ≤ ell) (hL : 1 ≤ L)
    (hK : 1 ≤ K) (hM : 0 < M) (hc : 0 < c)
    (hq : c*ρ/(δ*ell) ≤ q) (hF : c*ρ*M^2/L ≤ F)
    (hcount : q*F ≤ (16*K*L/ρ)^7*(L/((1/8:ℝ)*ρ))*M^2) :
    ρ ≤ max 1 ((8*16^7)/c^2)*ell*K*L*δ^(1/10:ℝ) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have he0 : 0 < ell := lt_of_lt_of_le zero_lt_one hell
  have hK0 : 0 ≤ K := by linarith
  have heq : (16*K*L/ρ)^7*(L/((1/8:ℝ)*ρ))*M^2 =
      (8*16^7)*K^7*(L/ρ)^8*M^2 := by
    field_simp [hρ.ne'] <;> ring
  rw [heq] at hcount
  have h := v122_combination_tenth_power ρ δ ell L K M c (8*16^7) q F
    hρ hδ he0 hL0 hK0 hM hc (by norm_num) hq hF hcount
  have hm : ρ^10 ≤ max 1 ((8*16^7)/c^2)*δ*ell*K^7*L^9 := by
    calc
      _ ≤ _ := h
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) ((8*16^7)/c^2))
          (show 0 ≤ δ*ell*K^7*L^9 by positivity)
        nlinarith only [hh]
  exact v202_tenth_to_linear ρ δ ell L K _ hρ.le hδ hell hL hK (le_max_left _ _) hm

end OpenAI086
