import OpenAI086.PaperProofs.PaperCubeChangesOfVariables
import OpenAI086.PaperProofs.PaperDiscreteInverseDomain

/-! V238.18: connect the product-grid quadrature to the actual discrete
U³ definition, and derive the continuous-input modulus on a compact set.
All declarations are proof candidates pending the pinned kernel build. -/
namespace OpenAI086
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : Fact (0 < (16:ℝ)) := ⟨by norm_num⟩

abbrev V23818Four (X : Type*) := X × X × X × X

/-- The three increments in the paper are precisely the three tuple coordinates. -/
def v23818Increments (G : Type*) : (G × G × G) ≃ (Fin 3 → G) where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun h := (h 0,h 1,h 2)
  left_inv p := by rcases p with ⟨a,b,c⟩; rfl
  right_inv h := by funext i; fin_cases i <;> rfl

theorem v23818_vertex_formula (L : ℕ) (ω : V2383Vertex)
    (z : V23818Four (ZMod (16*L))) :
    v2382Vertex ω z = z.1 + ∑ i : Fin 3, ((ω i).val : ZMod (16*L)) *
      (v23818Increments _ z.2) i := by
  have hb (i : Fin 3) (x : ZMod (16*L)) :
      (if ω i = 0 then 0 else x) = ((ω i).val : ZMod (16*L))*x := by
    generalize ω i = j
    fin_cases j <;> simp
  simp only [v2382Vertex, Fin.sum_univ_three, v23818Increments, hb]
  simp [add_comm, add_left_comm, add_assoc]

/-- Reindex a sum over the cyclic group by the actual natural representatives. -/
theorem v23818_range_sum {A : Type*} [AddCommMonoid A] (L : ℕ) [NeZero (16*L)] (f : ZMod (16*L) → A) :
    (∑ j ∈ Finset.range (16*L), f (j:ZMod (16*L))) = ∑ j, f j := by
  classical
  apply Finset.sum_bij (fun j _ => (j:ZMod (16*L)))
  · intro j hj; exact Finset.mem_univ _
  · intro j hj k hk h
    have hj' := ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
    have hk' := ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    exact hj'.symm.trans ((congrArg ZMod.val h).trans hk')
  · intro j hj
    exact ⟨j.val, Finset.mem_range.mpr (ZMod.val_lt j), ZMod.natCast_zmod_val j⟩
  · intro j hj; rfl

/-- Four-fold tuple sum is exactly the manuscript's raw cyclic cube. -/
theorem v23818_raw_reindex (L : ℕ) [NeZero (16*L)] (f : ZMod (16*L) → ℂ) :
    v27RawCube L f =
      (∑ z : V23818Four (ZMod (16*L)), v2385Raw (fun _ => f) z) /
        ((16*L:ℕ):ℂ)^4 := by
  classical
  unfold v27RawCube
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  let q : (Fin 3 → ZMod (16*L)) → ℂ := fun h =>
    ∏ ω : V2383Vertex,
      let z := f (x+∑ i : Fin 3, ((ω i).val : ZMod (16*L))*h i)
      if (∑ i : Fin 3, (ω i).val)%2=0 then z else star z
  calc
    _ = ∑ p : ZMod (16*L) × ZMod (16*L) × ZMod (16*L), q (v23818Increments _ p) :=
      (Equiv.sum_comp (v23818Increments (ZMod (16*L))) q).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [q, v2385Raw, v23818_vertex_formula]

/-- A normalized bound on the exact discrete cube: the denominator is not
an extra hypothesis. -/
theorem v23818_normalized_diff (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f g : ZMod (16*L) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖v27RawCube L f-v27RawCube L g‖ ≤
      8 * ((∑ x, ‖f x-g x‖) / (16*(L:ℝ))) := by
  have hp : 0 < (16:ℝ)*(L:ℝ) := by positivity
  have hh := v23816_finite_cube_diff f g hf hg
  rw [v23818_raw_reindex, v23818_raw_reindex, ← sub_div, norm_div, norm_pow]
  simp only [Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat] at *
  rw [ZMod.card] at hh
  push_cast at hh
  apply (div_le_iff₀ (pow_pos hp 4)).mpr
  calc
    _ ≤ 8*(16*(L:ℝ))^3 * ∑ x, ‖f x-g x‖ := hh
    _ = _ := by field_simp; ring

/-- One product-coordinate integration against the atomic grid, with its
actual normalization and arbitrary probability measure on the other factor. -/
theorem v23818_grid_outer {Y : Type*} [MeasurableSpace Y]
    (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (F : V23814Circle × Y → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) :
    (∫ z, F z ∂((v23817GridMeasure L hL).prod ρ)) =
      (((16*L:ℕ):ℂ)⁻¹) * ∑ j : ZMod (16*L), ∫ y, F (v23815Grid L hL j,y) ∂ρ := by
  letI : IsProbabilityMeasure (v23817GridMeasure L hL) := v23817_grid_probability L hL
  rw [v2388_fubini _ ρ F hF hB, v23817_grid_integral L hL _
    hF.stronglyMeasurable.integral_prod_right'.measurable, v23818_range_sum]
  simp [Complex.real_smul, Nat.cast_mul]

/-- The corresponding one-coordinate atomic integral. -/
theorem v23818_grid_single (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (F : V23814Circle → ℂ) (hF : Measurable F) :
    (∫ z, F z ∂v23817GridMeasure L hL) =
      (((16*L:ℕ):ℂ)⁻¹) * ∑ j : ZMod (16*L), F (v23815Grid L hL j) := by
  rw [v23817_grid_integral L hL F hF, v23818_range_sum]
  simp [Complex.real_smul, Nat.cast_mul]

/-- Tensor integration is exactly the normalized four-fold cyclic sum. -/
theorem v23818_grid_four (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (F : V23818Four V23814Circle → ℂ) (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ 1) :
    (∫ z, F z ∂v2381CubeMeasure (v23817GridMeasure L hL)) =
      (∑ z : V23818Four (ZMod (16*L)), F (v23815Grid L hL z.1,
        v23815Grid L hL z.2.1, v23815Grid L hL z.2.2.1, v23815Grid L hL z.2.2.2)) /
        ((16*L:ℕ):ℂ)^4 := by
  let ν := v23817GridMeasure L hL
  letI : IsProbabilityMeasure ν := v23817_grid_probability L hL
  let e := v23815Grid L hL
  let k : ℂ := (((16*L:ℕ):ℂ)⁻¹)
  have h3 (a b c : V23814Circle) : (∫ d, F (a,b,c,d) ∂ν) = k * ∑ j, F (a,b,c,e j) :=
    v23818_grid_single L hL _ (hF.comp (by fun_prop))
  have h2 (a b : V23814Circle) : (∫ z : V23814Circle × V23814Circle, F (a,b,z.1,z.2) ∂(ν.prod ν)) =
      k * ∑ j, k * ∑ l, F (a,b,e j,e l) := by
    rw [v23818_grid_outer L hL ν _ (hF.comp (by fun_prop)) (fun z => hB (a,b,z.1,z.2))]
    simp_rw [h3]
    try rfl
  have h1 (a : V23814Circle) : (∫ z : V23814Circle × V23814Circle × V23814Circle, F (a,z) ∂(ν.prod (ν.prod ν))) =
      k * ∑ i, k * ∑ j, k * ∑ l, F (a,e i,e j,e l) := by
    rw [v23818_grid_outer L hL (ν.prod ν) _ (hF.comp (by fun_prop)) (fun z => hB (a,z))]
    simp_rw [h2]
    try rfl
  change (∫ z, F z ∂(ν.prod (ν.prod (ν.prod ν)))) = _
  rw [v23818_grid_outer L hL (ν.prod (ν.prod ν)) F hF hB]
  simp_rw [h1, Fintype.sum_prod_type, ← Finset.mul_sum]
  simp only [k, e, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- Connect the empirical measure to the paper's actual `v27RawCube`. -/
theorem v23818_empirical_raw (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f : V23814Circle → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ z, v2385Raw (fun _ => f) z ∂v2381CubeMeasure (v23817GridMeasure L hL)) =
      v27RawCube L (fun j => f (v23815Grid L hL j)) := by
  rw [v23818_grid_four L hL _ (v2388_raw_measurable _ (fun _ => hf))
    (v2388_raw_bound _ (fun _ => hb)), v23818_raw_reindex]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  exact (v23816_grid_raw L hL (fun _ => f) z).symm

/-- Continuous cube integrand, with each of its eight factors continuous. -/
theorem v23818_raw_continuous (f : V23814Circle → ℂ) (hf : Continuous f) :
    Continuous (v2385Raw (fun _ => f)) := by
  have hv (ω : V2383Vertex) : Continuous (v2382Vertex (G:=V23814Circle) ω) := by
    unfold v2382Vertex
    split_ifs <;> fun_prop
  have he : v2385Raw (fun _ => f) = fun z : V23818Four V23814Circle =>
      v2385Half (fun _ => f) 0 (z.2.1,z.2.2.1) z.1 *
        star (v2385Half (fun _ => f) 1 (z.2.1,z.2.2.1) (z.1+z.2.2.2)) := by
    funext z
    rcases z with ⟨x,a,b,c⟩
    exact v2385_mixed_face (fun _ => f) x a b c
  rw [he]
  unfold v2385Half
  fun_prop

/-- The section lift is jointly continuous, not just pointwise continuous. -/
theorem v23818_section_continuous (F : V23818Four V23814Circle → ℂ)
    (hF : Continuous F) (i : Fin 4) :
    Continuous (fun p : ℝ × V23818Four V23814Circle =>
      v23817Section F i p.2 (p.1:V23814Circle)) := by
  unfold v23817Section
  split_ifs <;> fun_prop

/-- Uniform modulus over every fixed choice of the other three coordinates.
Use compactness of [0,16] times the compact torus, not continuity at an
individual sample point. -/
theorem v23818_section_modulus (F : V23818Four V23814Circle → ℂ)
    (hF : Continuous F) (i : Fin 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y : ℝ) (z : V23818Four V23814Circle),
      x ∈ Set.Icc (0:ℝ) 16 → y ∈ Set.Icc (0:ℝ) 16 → |x-y| < δ →
      ‖v23817Section F i z (x:V23814Circle)-v23817Section F i z (y:V23814Circle)‖ < ε := by
  let K : Set (ℝ × V23818Four V23814Circle) := Set.Icc 0 16 ×ˢ Set.univ
  let H := fun p : ℝ × V23818Four V23814Circle => v23817Section F i p.2 (p.1:V23814Circle)
  have hc : Continuous H := v23818_section_continuous F hF i
  have hk : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hu := hk.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro x y z hx hy hxy
  have hd : dist (x,z) (y,z) < δ := by
    simp [Prod.dist_eq, Real.dist_eq, abs_nonneg, hxy]
  have hh := h (show (x,z) ∈ K from ⟨hx,Set.mem_univ _⟩)
    (show (y,z) ∈ K from ⟨hy,Set.mem_univ _⟩) hd
  simpa [H, dist_eq_norm] using hh

/-- Uniform mesh oscillation follows from compactness. -/
theorem v23818_eventual_mesh (F : V23818Four V23814Circle → ℂ)
    (hF : Continuous F) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin 4) (z : V23818Four V23814Circle) (j : ℕ),
      j < 16*(n+1) → ∀ x ∈ Set.Ioc ((j:ℝ)/((n+1:ℕ):ℝ)) (((j+1:ℕ):ℝ)/((n+1:ℕ):ℝ)),
      ‖v23817Section F i z (x:V23814Circle)-
        v23817Section F i z (((j:ℝ)/((n+1:ℕ):ℝ):ℝ):V23814Circle)‖ ≤ ε := by
  apply Filter.eventually_all.mpr
  intro i
  obtain ⟨δ,hδ,hm⟩ := v23818_section_modulus F hF i ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z j hj x hx
  have hp : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hsmall : 1/((n+1:ℕ):ℝ) < δ := by
    apply (div_lt_iff₀ hp).mpr
    have hh := (div_lt_iff₀ hδ).mp hN
    have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hh' : (N:ℝ)*δ ≤ (n:ℝ)*δ := mul_le_mul_of_nonneg_right hn' hδ.le
    push_cast
    nlinarith
  have hleft : 0 ≤ (j:ℝ)/((n+1:ℕ):ℝ) := by positivity
  have hright : ((j+1:ℕ):ℝ)/((n+1:ℕ):ℝ) ≤ 16 := by
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast (show j+1 ≤ 16*(n+1) by omega)
  have hgap : |x-(j:ℝ)/((n+1:ℕ):ℝ)| ≤ 1/((n+1:ℕ):ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
    have hh : (((j+1:ℕ):ℝ)/((n+1:ℕ):ℝ)) = (j:ℝ)/((n+1:ℕ):ℝ)+1/((n+1:ℕ):ℝ) := by
      push_cast; ring
    linarith [hx.2]
  exact (hm x _ z ⟨hleft.trans hx.1.le,hx.2.trans hright⟩
    ⟨hleft,hx.1.le.trans (hx.2.trans hright)⟩ (hgap.trans_lt hsmall)).le

/-- The continuous quadrature theorem no longer assumes a mesh modulus. -/
theorem v23818_continuous_grid_limit (F : V23818Four V23814Circle → ℂ)
    (hF : Continuous F) (hB : ∀ z, ‖F z‖ ≤ 1) :
    Tendsto (fun n : ℕ => ∫ z, F z ∂v2381CubeMeasure (v23817GridMeasure (n+1) (by omega)))
      atTop (𝓝 (∫ z, F z ∂v2381CubeMeasure v23814Haar)) := by
  apply v23817_circle_limit F hF.measurable hB
  · intro i z a b
    have hc : Continuous (fun x : ℝ => v23817Section F i z (x:V23814Circle)) :=
      (v23818_section_continuous F hF i).comp (by fun_prop)
    exact hc.intervalIntegrable a b
  · exact v23818_eventual_mesh F hF

/-- Endpoint-sampled cyclic cube converges to the Haar cube for every
continuous unit-bounded circle function. -/
theorem v23818_sample_limit (f : V23814Circle → ℂ) (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @v27RawCube (n+1) ⟨by omega⟩
      (fun j => f (v23815Grid (n+1) (by omega) j))) atTop
      (𝓝 (v2388Product v23814Haar (fun _ => f))) := by
  have h := v23818_continuous_grid_limit (v2385Raw (fun _ => f))
    (v23818_raw_continuous f hf) (v2388_raw_bound _ (fun _ => hb))
  unfold v2388Product
  convert h using 1
  funext n
  exact (v23818_empirical_raw (n+1) (by omega) f hf.measurable hb).symm

/-- Cell sequence on the *whole* circle, not just on [0,1). -/
def v23818Cells (L : ℕ) (f : V23814Circle → ℂ) (j : ZMod (16*L)) : ℂ :=
  v23815CellMean L (fun x : ℝ => f (x:V23814Circle)) j.val

theorem v23818_cells_bound (L : ℕ) (hL : 0 < L) (f : V23814Circle → ℂ)
    (hb : ∀ x, ‖f x‖ ≤ 1) (j : ZMod (16*L)) : ‖v23818Cells L f j‖ ≤ 1 := by
  exact v23815_cell_mean_bound L j.val hL _ 1 (fun x _ => hb _)

/-- On continuous input the actual cell means are uniformly close to endpoint samples. -/
theorem v23818_cell_sample_eventual (f : V23814Circle → ℂ) (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ZMod (16*(n+1)),
      ‖v23818Cells (n+1) f j-f (v23815Grid (n+1) (by omega) j)‖ ≤ ε := by
  let F : V23818Four V23814Circle → ℂ := fun z => f z.1
  have hF : Continuous F := hf.comp continuous_fst
  filter_upwards [v23818_eventual_mesh F hF ε hε] with n hn
  letI : NeZero (16*(n+1)) := ⟨by omega⟩
  intro j
  rw [v23818Cells, v23815_grid_val]
  apply v23815_cell_sample_error (n+1) j.val (by omega)
  · have hc : Continuous (fun x : ℝ => f (x:V23814Circle)) := by fun_prop
    exact hc.intervalIntegrable _ _
  · intro x hx
    simpa [v23817Section, F] using hn 0 (0,0,0,0) j.val (ZMod.val_lt j) x hx

/-- A uniformly small pointwise difference controls the normalized sum. -/
theorem v23818_normalized_uniform (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f g : ZMod (16*L) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (ε : ℝ) (h : ∀ x, ‖f x-g x‖ ≤ ε) : ‖v27RawCube L f-v27RawCube L g‖ ≤ 8*ε := by
  have hp : 0 < (16:ℝ)*(L:ℝ) := by positivity
  apply (v23818_normalized_diff L hL f g hf hg).trans
  have hs : (∑ x : ZMod (16*L), ‖f x-g x‖) ≤ (16*(L:ℝ))*ε := by
    calc
      _ ≤ ∑ _x : ZMod (16*L), ε := Finset.sum_le_sum (fun x _ => h x)
      _ = _ := by simp [ZMod.card, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
  gcongr
  exact (div_le_iff₀ hp).mpr hs

/-- The desired Riemann-sum convergence for cell averages of continuous input.
The density step for general measurable input is still separate. -/
theorem v23818_continuous_cell_limit (f : V23814Circle → ℂ) (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun n : ℕ => @v27RawCube (n+1) ⟨by omega⟩ (v23818Cells (n+1) f)) atTop
      (𝓝 (v2388Product v23814Haar (fun _ => f))) := by
  apply v2384_transfer_limit
  intro ε hε
  refine ⟨v2388Product v23814Haar (fun _ => f),
    (fun n : ℕ => @v27RawCube (n+1) ⟨by omega⟩ (fun j => f (v23815Grid (n+1) (by omega) j))),
    ?_, ?_, v23818_sample_limit f hf hb⟩
  · rw [sub_self, norm_zero]
    positivity
  · filter_upwards [v23818_cell_sample_eventual f hf ε hε] with n hn
    letI : NeZero (16*(n+1)) := ⟨by omega⟩
    exact v23818_normalized_uniform (n+1) (by omega) _ _
      (v23818_cells_bound (n+1) (by omega) f hb) (fun j => hb _) ε hn

/-- Exact full-circle L¹ contraction, including all 16L cells.  The
right-hand side has the probability-Haar normalization 1/16. -/
theorem v23818_full_cell_contract (L : ℕ) [NeZero (16*L)] (hL : 0 < L)
    (f g : V23814Circle → ℂ)
    (hf : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => f (x:V23814Circle)) volume a b)
    (hg : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => g (x:V23814Circle)) volume a b)
    (hd : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => ‖f (x:V23814Circle)-g (x:V23814Circle)‖) volume a b) :
    (∑ j : ZMod (16*L), ‖v23818Cells L f j-v23818Cells L g j‖)/(16*(L:ℝ)) ≤
      (1/16:ℝ)*∫ x in (0:ℝ)..16, ‖f (x:V23814Circle)-g (x:V23814Circle)‖ := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  rw [← v23818_range_sum L]
  apply (div_le_iff₀ (by positivity : 0 < 16*(L:ℝ))).mpr
  have hpart := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun j : ℕ => (j:ℝ)/L) (n:=16*L) (fun k _ => hd _ _)
  have he : (((16*L:ℕ):ℝ)/L) = 16 := by push_cast; field_simp
  simp only [Nat.cast_zero, zero_div, he] at hpart
  calc
    _ ≤ ∑ j ∈ Finset.range (16*L), (L:ℝ)*∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L,
        ‖f (x:V23814Circle)-g (x:V23814Circle)‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [v23818Cells, v23818Cells, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj),
        v23815_cell_mean_sub L j hL _ _ (hf _ _) (hg _ _), v23815CellMean,
        norm_smul, Real.norm_eq_abs, abs_of_pos hp]
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply intervalIntegral.norm_integral_le_integral_norm
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hp.le
    _ = _ := by rw [← Finset.mul_sum, hpart]; ring

end
end OpenAI086

#print axioms OpenAI086.v23818_vertex_formula
#print axioms OpenAI086.v23818_range_sum
#print axioms OpenAI086.v23818_raw_reindex
#print axioms OpenAI086.v23818_normalized_diff
#print axioms OpenAI086.v23818_grid_outer
#print axioms OpenAI086.v23818_grid_single
#print axioms OpenAI086.v23818_grid_four
#print axioms OpenAI086.v23818_empirical_raw
#print axioms OpenAI086.v23818_raw_continuous
#print axioms OpenAI086.v23818_section_continuous
#print axioms OpenAI086.v23818_section_modulus

#print axioms OpenAI086.v23818_eventual_mesh
#print axioms OpenAI086.v23818_continuous_grid_limit
#print axioms OpenAI086.v23818_sample_limit
#print axioms OpenAI086.v23818_cells_bound
#print axioms OpenAI086.v23818_cell_sample_eventual
#print axioms OpenAI086.v23818_normalized_uniform
#print axioms OpenAI086.v23818_continuous_cell_limit

#print axioms OpenAI086.v23818_full_cell_contract
