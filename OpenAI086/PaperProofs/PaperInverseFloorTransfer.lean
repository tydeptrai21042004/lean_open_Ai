import OpenAI086.Section04_QuadraticCharts.InverseTransfer
import OpenAI086.PaperProofs.PaperInverseMeshInput

/-! V238.22: p.25 floor interpolation and correlation transfer.
The lattice sums below are finite restrictions of the displayed chart
sums. Support coverage and a partition of unity are explicit premises.
The Gevrey complexity estimate and full V228Chart realization remain open.
No claim of kernel verification is made. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
noncomputable section

section Lift
variable {E J : Type*} [AddCommGroup E] [Module ℝ E]

/-- The finite horizontal chart evaluated at a real argument. -/
def v23822FiniteAtom (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (θ : E)
    (χ : E → ℂ) (lattice : J → E) (s : Finset J) (lam β v : ℝ) : ℂ :=
  ∑ n ∈ s, χ (v • θ-lattice n) *
    v115Phase (lam*v^2+β*v+C (v • θ) (v • θ-lattice n))

/-- The phase of one term of the enlarged chart of p.25. The central
partition coordinate contributes only its partition weight. -/
def v23822LiftPhase (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (θ w : E)
    (lam β v h : ℝ) : ℝ :=
  lam*v^2+β*v+C (v • θ) w-(2*lam+C θ θ)*v*h-h*C θ w+
    (lam+C θ θ)*h^2-β*h

/-- The expanded chart term really equals a sample term, including the
shift of the amplitude. This uses the earlier exact bilinear identity. -/
theorem v23822_lift_term (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (θ n : E)
    (χ : E → ℂ) (lam β v m : ℝ) :
    χ (v • θ-n-(v-m) • θ) *
      v115Phase (v23822LiftPhase C θ (v • θ-n) lam β v (v-m)) =
    χ (m • θ-n) * v115Phase (lam*m^2+β*m+C (m • θ) (m • θ-n)) := by
  have ha : v • θ-n-(v-m) • θ = m • θ-n := by
    rw [sub_smul]
    abel
  rw [ha, v23822LiftPhase, v215_floor_bilinear_identity]

/-- Collapse the horizontal and partition-coordinate sums, then select
the unique open cell. Unlike a phase-only identity this includes the
amplitude, the cutoff and all three finite sums. -/
theorem v23822_floor_sum (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (θ : E)
    (χ : E → ℂ) (lattice : J → E) (s : Finset J)
    (η ρ : ℝ → ℂ) (t u : Finset ℤ) (lam β v : ℝ)
    (hm : ⌊v⌋ ∈ t)
    (hη : ∀ h, h ≤ 0 ∨ 1 ≤ h → η h = 0)
    (hρ : ∑ l ∈ u, ρ ((2*lam+C θ θ)*v-(l:ℝ)) = 1) :
    (∑ m ∈ t, η (v-(m:ℝ)) *
      (∑ n ∈ s, (χ (v • θ-lattice n-(v-(m:ℝ)) • θ) *
        v115Phase (v23822LiftPhase C θ (v • θ-lattice n) lam β v (v-(m:ℝ)))) *
      (∑ l ∈ u, ρ ((2*lam+C θ θ)*v-(l:ℝ)))) =
      η (v-(⌊v⌋:ℝ)) * v23822FiniteAtom C θ χ lattice s lam β (⌊v⌋:ℝ) := by
  simp only [hρ, mul_one]
  simp_rw [v23822_lift_term]
  exact v215_floor_selector t v η
    (fun m => v23822FiniteAtom C θ χ lattice s lam β (m:ℝ)) hm hη

/-- Samplewise boundedness suffices for pointwise boundedness of the
interpolant; no derivative or frequency bound is used. -/
theorem v23822_floor_bound (η : ℝ → ℂ) (a : ℤ → ℂ)
    (he : ∀ h, ‖η h‖ ≤ 1) (ha : ∀ m, ‖a m‖ ≤ 1) (v : ℝ) :
    ‖η (v-(⌊v⌋:ℝ))*a ⌊v⌋‖ ≤ 1 := by
  rw [norm_mul]
  calc
    _ ≤ 1*‖a ⌊v⌋‖ := mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)
    _ ≤ 1 := by simpa using ha ⌊v⌋
end Lift

/-- The floor of Lx is j in the interior of the j-th cell. -/
theorem v23822_mesh_floor (L j : ℕ) (hL : 0 < L) (x : ℝ)
    (hx : x ∈ Set.Ioo ((j:ℝ)/L) (((j+1:ℕ):ℝ)/L)) :
    ⌊(L:ℝ)*x⌋ = (j:ℤ) := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have h0 := (div_lt_iff₀ hp).mp hx.1
  have h1 := (lt_div_iff₀ hp).mp hx.2
  push_cast at h1
  apply le_antisymm
  · have hh : (⌊(L:ℝ)*x⌋:ℝ) < (j:ℝ)+1 := by
      linarith [Int.floor_le ((L:ℝ)*x)]
    have hh' : ⌊(L:ℝ)*x⌋ < (j:ℤ)+1 := by exact_mod_cast hh
    omega
  · apply Int.le_floor.mpr
    push_cast
    linarith

/-- Exact integration on one open mesh cell. Endpoint values have no
influence on the interval integral. -/
theorem v23822_cell_correlation (L j : ℕ) (hL : 0 < L)
    (f : ℝ → ℂ) (a : ℤ → ℂ) :
    (∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, f x*a ⌊(L:ℝ)*x⌋) =
      (∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, f x)*a (j:ℤ) := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have hab : (j:ℝ)/L ≤ ((j+1:ℕ):ℝ)/L :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hp.le
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  rw [v23822_mesh_floor L j hL x hx]

/-- The manuscript's exact averaging equality on [0,1], before the
endpoint cutoff. Integrability of the bounded step product is explicit. -/
theorem v23822_mesh_correlation (L : ℕ) (hL : 0 < L)
    (f : ℝ → ℂ) (a : ℤ → ℂ)
    (hf : ∀ b c : ℝ, IntervalIntegrable (fun x => f x*a ⌊(L:ℝ)*x⌋) volume b c) :
    (∫ x in (0:ℝ)..1, f x*a ⌊(L:ℝ)*x⌋) =
      (L:ℝ)⁻¹ • ∑ j ∈ Finset.range L, v23815CellMean L f j*a (j:ℤ) := by
  have hp : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hpart := v23815_integral_partition L L (fun x => f x*a ⌊(L:ℝ)*x⌋) hf
  rw [div_self hp] at hpart
  rw [← hpart]
  simp_rw [v23822_cell_correlation L _ hL]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [v23815CellMean, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- The loss in the final correlation is controlled by the actual L1
cutoff defect. This is not an assumed bound on the correlation itself. -/
theorem v23822_cutoff_error (L : ℕ) (f : ℝ → ℂ) (a : ℤ → ℂ) (η : ℝ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (ha : ∀ m, ‖a m‖ ≤ 1)
    (hi : IntervalIntegrable (fun x => f x*a ⌊(L:ℝ)*x⌋) volume 0 1)
    (hj : IntervalIntegrable (fun x => f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋)) volume 0 1)
    (hk : IntervalIntegrable (fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) volume 0 1) :
    ‖(∫ x in (0:ℝ)..1, f x*a ⌊(L:ℝ)*x⌋) -
      (∫ x in (0:ℝ)..1, f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋))‖ ≤
      ∫ x in (0:ℝ)..1, ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖ := by
  rw [← intervalIntegral.integral_sub hi hj]
  calc
    _ ≤ ∫ x in (0:ℝ)..1, ‖f x*a ⌊(L:ℝ)*x⌋ -
      f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hi.sub hj).norm hk
      intro x _
      rw [show f x*a ⌊(L:ℝ)*x⌋ - f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋) =
        (f x*a ⌊(L:ℝ)*x⌋)*(1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))) by ring, norm_mul, norm_mul]
      calc
        _ ≤ (1*1)*‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖ := by
          gcongr
          · exact hf x
          · exact ha _
        _ = _ := by ring

/-- Real cutoff defect on a mesh cell, measured on the two endpoint
strips. The middle vanishes, so only their total length contributes. -/
theorem v23822_cell_cutoff_defect (L j : ℕ) (hL : 0 < L)
    (η : ℝ → ℂ) (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hb : ∀ t, ‖1-η t‖ ≤ 1)
    (hm : ∀ t ∈ Set.Icc ε (1-ε), η t = 1)
    (hi : ∀ b c : ℝ, IntervalIntegrable
      (fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) volume b c) :
    (∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L,
      ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) ≤ 2*ε/(L:ℝ) := by
  let F : ℝ → ℝ := fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖
  let a : ℝ := (j:ℝ)/L
  let b : ℝ := ((j:ℝ)+ε)/L
  let c : ℝ := ((j:ℝ)+1-ε)/L
  let d : ℝ := ((j+1:ℕ):ℝ)/L
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hp.le
  have hbc : b ≤ c := div_le_div_of_nonneg_right (by linarith) hp.le
  have hcd : c ≤ d := by
    apply div_le_div_of_nonneg_right _ hp.le
    push_cast
    linarith
  have hzero : (∫ x in b..c, F x) = 0 := by
    calc
      _ = ∫ x in b..c, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hbc
        intro x hx
        have hfloor := v23822_mesh_floor L j hL x
          ⟨hab.trans_lt hx.1, hx.2.trans_le hcd⟩
        have hleft := (div_lt_iff₀ hp).mp hx.1
        have hright := (lt_div_iff₀ hp).mp hx.2
        change (j:ℝ)+ε < x*(L:ℝ) at hleft
        change x*(L:ℝ) < (j:ℝ)+1-ε at hright
        have hfrac : (L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ) ∈ Set.Icc ε (1-ε) := by
          rw [hfloor]
          push_cast
          exact ⟨by linarith, by linarith⟩
        change ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖ = 0
        rw [hm _ hfrac, sub_self, norm_zero]
      _ = 0 := by simp
  have hstrip (r s : ℝ) (hrs : r ≤ s) : (∫ x in r..s, F x) ≤ s-r := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=F) (a:=r) (b:=s) (C:=1) (fun x _ => by
        simpa [F, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hb ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ)))
    rw [abs_of_nonneg (sub_nonneg.mpr hrs), one_mul] at h
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c)
  have hsplit' := intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c d)
  change (∫ x in a..d, F x) ≤ _
  rw [← hsplit', ← hsplit, hzero, add_zero]
  calc
    _ ≤ (b-a)+(d-c) := add_le_add (hstrip a b hab) (hstrip c d hcd)
    _ = 2*ε/(L:ℝ) := by
      dsimp [a,b,c,d]
      push_cast
      ring

/-- Sum the cell defects. The loss is 2ε, independently of the mesh. -/
theorem v23822_total_cutoff_defect (L : ℕ) (hL : 0 < L)
    (η : ℝ → ℂ) (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hb : ∀ t, ‖1-η t‖ ≤ 1)
    (hm : ∀ t ∈ Set.Icc ε (1-ε), η t = 1)
    (hi : ∀ b c : ℝ, IntervalIntegrable
      (fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) volume b c) :
    (∫ x in (0:ℝ)..1, ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) ≤ 2*ε := by
  have hp : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  let F : ℝ → ℝ := fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖
  have hpart := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun j : ℕ => (j:ℝ)/L) (n:=L) (fun k _ => hi ((k:ℝ)/L) (((k+1:ℕ):ℝ)/L))
  change (∑ j ∈ Finset.range L, ∫ x in (j:ℝ)/L..((j+1:ℕ):ℝ)/L, F x) =
    (∫ x in (0:ℝ)/L..(L:ℝ)/L, F x) at hpart
  rw [zero_div, div_self hp] at hpart
  change (∫ x in (0:ℝ)..1, F x) ≤ _
  rw [← hpart]
  calc
    _ ≤ ∑ _j ∈ Finset.range L, 2*ε/(L:ℝ) :=
      Finset.sum_le_sum (fun j _ => v23822_cell_cutoff_defect L j hL η ε he he' hb hm hi)
    _ = 2*ε := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- Reverse triangle inequality gives the final positive correlation
once the independent cutoff-defect estimate is supplied. -/
theorem v23822_correlation_lower (z w : ℂ) (κ ε : ℝ)
    (hz : κ ≤ ‖z‖) (herr : ‖z-w‖ ≤ ε) : κ-ε ≤ ‖w‖ := by
  have h := norm_add_le (z-w) w
  rw [sub_add_cancel] at h
  linarith

/-- The quantitative final correlation step of p.26, conditional on
having the sampled witness and an integrable cutoff with the specified
plateau. No assertion about the new chart's Gevrey complexity is made. -/
theorem v23822_transfer_correlation (L : ℕ) (hL : 0 < L)
    (f : ℝ → ℂ) (a : ℤ → ℂ) (η : ℝ → ℂ) (κ ε : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (ha : ∀ m, ‖a m‖ ≤ 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (hκ : ε ≤ κ/8)
    (hb : ∀ t, ‖1-η t‖ ≤ 1)
    (hm : ∀ t ∈ Set.Icc ε (1-ε), η t = 1)
    (hi : ∀ b c : ℝ, IntervalIntegrable (fun x => f x*a ⌊(L:ℝ)*x⌋) volume b c)
    (hj : IntervalIntegrable (fun x => f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋)) volume 0 1)
    (hk : ∀ b c : ℝ, IntervalIntegrable (fun x => ‖1-η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))‖) volume b c)
    (hw : κ ≤ ‖(L:ℝ)⁻¹ • ∑ j ∈ Finset.range L, v23815CellMean L f j*a (j:ℤ)‖) :
    3*κ/4 ≤ ‖∫ x in (0:ℝ)..1,
      f x*(η ((L:ℝ)*x-(⌊(L:ℝ)*x⌋:ℝ))*a ⌊(L:ℝ)*x⌋)‖ := by
  have hz := v23822_mesh_correlation L hL f a hi
  rw [← hz] at hw
  have herr := (v23822_cutoff_error L f a η hf ha (hi 0 1) hj (hk 0 1)).trans
    (v23822_total_cutoff_defect L hL η ε he he' hb hm hk)
  have h := v23822_correlation_lower _ _ κ (2*ε) hw herr
  linarith

end
end OpenAI086

#print axioms OpenAI086.v23822_lift_term
#print axioms OpenAI086.v23822_floor_sum
#print axioms OpenAI086.v23822_floor_bound
#print axioms OpenAI086.v23822_mesh_floor
#print axioms OpenAI086.v23822_cell_correlation
#print axioms OpenAI086.v23822_mesh_correlation
#print axioms OpenAI086.v23822_cutoff_error
#print axioms OpenAI086.v23822_correlation_lower
#print axioms OpenAI086.v23822_cell_cutoff_defect
#print axioms OpenAI086.v23822_total_cutoff_defect

#print axioms OpenAI086.v23822_transfer_correlation
