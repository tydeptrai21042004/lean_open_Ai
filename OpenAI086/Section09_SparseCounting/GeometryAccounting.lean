import OpenAI086.Section09_SparseCounting.OutputGeometry

/-! V130–V131: make the remaining uniform geometric obligation explicit.
The actual geometric theorem is not declared. All constants below are
quantified independently of the number of scales and real frequencies. -/
namespace OpenAI086

/-- Sum the combination masses and substitute the two construction
budgets. The factor L^29 is derived, rather than assumed. -/
theorem v130_geometry_accounting {I : Type*} (S : Finset I) (ρ : I → ℝ)
    (mass L ell α κ δ J K C0 C1 C2 : ℝ)
    (hL : 1 ≤ L) (hell : 1 ≤ ell) (hα : 0 < α) (hκ : 0 < κ) (hδ : 0 < δ)
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (hc0 : 0 ≤ C0) (hc1 : 0 ≤ C1) (hc2 : 0 ≤ C2)
    (hJcap : J ≤ C0*L/α) (hKcap : K ≤ C1*(L/κ)^6)
    (hcount : (S.card:ℝ) ≤ 4*J^4*K^3)
    (hρ : ∀ i ∈ S, ρ i ≤ C2*ell*K*L*δ^(1/10:ℝ))
    (hm : mass ≤ 4*J*κ+6*Real.sqrt (L*α)+∑ i ∈ S, ρ i) :
    mass ≤ 4*C0*(L*κ/α)+6*Real.sqrt (L*α)+
      (4*C2*C0^4*C1^4)*ell*L^29/(α^4*κ^24)*δ^(1/10:ℝ) := by
  have hL0 : 0 ≤ L := by linarith
  have he0 : 0 ≤ ell := by linarith
  have hδp := Real.rpow_nonneg hδ.le (1/10:ℝ)
  have hc : 0 ≤ C2*ell*K*L*δ^(1/10:ℝ) := by positivity
  have hs : (∑ i ∈ S, ρ i) ≤ 4*C2*ell*L*δ^(1/10:ℝ)*J^4*K^4 := by
    calc
      _ ≤ ∑ _i ∈ S, C2*ell*K*L*δ^(1/10:ℝ) := Finset.sum_le_sum hρ
      _ = (S.card:ℝ)*(C2*ell*K*L*δ^(1/10:ℝ)) := by simp
      _ ≤ (4*J^4*K^3)*(C2*ell*K*L*δ^(1/10:ℝ)) := mul_le_mul_of_nonneg_right hcount hc
      _ = _ := by ring
  have hpJ := pow_le_pow_left₀ hJ hJcap 4
  have hpK := pow_le_pow_left₀ hK hKcap 4
  have hs' : (∑ i ∈ S, ρ i) ≤
      (4*C2*C0^4*C1^4)*ell*L^29/(α^4*κ^24)*δ^(1/10:ℝ) := by
    calc
      _ ≤ _ := hs
      _ = (4*C2*ell*L*δ^(1/10:ℝ))*(J^4*K^4) := by ring
      _ ≤ (4*C2*ell*L*δ^(1/10:ℝ))*((C0*L/α)^4*(C1*(L/κ)^6)^4) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hpJ hpK (by positivity) (by positivity)) (by positivity)
      _ = _ := by field_simp [hα.ne',hκ.ne'] <;> ring
  have hj := mul_le_mul_of_nonneg_right hJcap (show 0 ≤ 4*κ by positivity)
  have heq : C0*L/α*(4*κ) = 4*C0*(L*κ/α) := by ring
  rw [heq] at hj
  linarith

/-- The remaining uniform statement on p.87. This is a named open goal,
not a new axiom, and includes all actual progression data. -/
noncomputable def V131UniformGeometryGoal : Prop :=
  ∃ Cres C δ0 : ℝ, 0 < Cres ∧ 0 ≤ C ∧ 0 < δ0 ∧ δ0 ≤ 1 ∧
    ∀ (d : ℕ) (D : V116ProgressionData d), V116SparseHypotheses D Cres 1000 →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
        let α := δ^(1/1040:ℝ)
        let κ := α*α
        (∑ s ∈ v117SparseScales D δ, (D.count s:ℝ))/D.M^2 ≤
          C*(D.L*κ/α + Real.sqrt (D.L*α) + v116SparseLog D*D.L^29*
            α^(-4:ℝ)*κ^(-24:ℝ)*δ^(1/10:ℝ))

/-- Explicit implication of the remaining uniform geometry goal to the
original sparse-mass target. No additional per-instance assumption. -/
theorem v131_sparse_from_uniform_geometry (h : V131UniformGeometryGoal) : V116SparseMassGoal := by
  classical
  obtain ⟨Cres,C,δ0,hres,hC,hδ0,hδ01,hgeom⟩ := h
  refine ⟨max (3*C) (δ0^(-1/2080:ℝ)),Cres,?_,hres,?_⟩
  · exact lt_of_lt_of_le (Real.rpow_pos_of_pos hδ0 _) (le_max_right _ _)
  · intro d D H δ hd hd1
    have hcard : 1 < D.core.card := by rcases H.core_card with hc | hc <;> omega
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcard
    exact v122_actual_sparse_from_geometry D Cres C δ0 H hC hδ0 hδ01 i j hi hj hij δ hd hd1
      (fun hc => hgeom d D H δ hd hc)

/-- Powered counting on the actual tuple data at the fixed exponent
p0 = 1-1/4160. Lemma 9.1 remains an explicit premise here. -/
theorem v131_powered_from_sparse {d : ℕ} (D : V116ProgressionData d) (Cres C : ℝ)
    (H : V116SparseHypotheses D Cres) (hC : 0 ≤ C)
    (hmass : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∑ s ∈ D.scales.filter (fun s => (D.count s:ℝ) ≤ δ*D.M^2), (D.count s:ℝ)) ≤
        C*v116SparseLog D*D.L^29*δ^(1/2080:ℝ)*D.M^2) :
    (∑ s ∈ D.scales, (D.count s:ℝ)^(1-1/4160:ℝ)) ≤
      (D.M^2)^(1-1/4160:ℝ) * ((C*v116SparseLog D*D.L^29)/
        ((1/2:ℝ)^(1-(1-1/4160):ℝ)*(1-(1/2:ℝ)^(1/2080:ℝ)/(1/2:ℝ)^(1-(1-1/4160):ℝ)))) := by
  have hcard : 1 < D.core.card := by rcases H.core_card with hc | hc <;> omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcard
  exact v116_actual_powered_count D Cres C (1-1/4160) H hC (by norm_num) (by norm_num)
    (by norm_num) i j hi hj hij hmass

end OpenAI086
