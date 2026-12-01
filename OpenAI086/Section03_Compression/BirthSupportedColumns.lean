import OpenAI086.PaperProofs.PaperV98CompressionColumnEnergy

/-! V201: the birth extension on p.7 must set BOTH the physical and
private coordinate to zero off the birth cell. Extending only the
physical coordinate does not satisfy the support hypothesis of V98.
Construct the actual L² columns and apply that energy theorem. -/
namespace OpenAI086
open MeasureTheory
local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def v201BirthColumn {Ω : Type*} {n : ℕ} (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (i : Fin n) : Ω → V44Value n :=
  (birth i).indicator (v44PrivateColumn φ a i)

theorem v201_birth_column_on {Ω : Type*} {n : ℕ} (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (i : Fin n) (x : Ω) (hx : x ∈ birth i) :
    v201BirthColumn birth φ a i x = v44PrivateColumn φ a i x := by
  simp [v201BirthColumn,Set.indicator_of_mem hx]

theorem v201_birth_column_off {Ω : Type*} {n : ℕ} (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (i : Fin n) (x : Ω) (hx : x ∉ birth i) :
    v201BirthColumn birth φ a i x = 0 := by
  simp [v201BirthColumn,Set.indicator_of_notMem hx]

theorem v201_birth_column_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hm : ∀ i, AEStronglyMeasurable (v201BirthColumn birth φ a i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ a i x‖ ≤ D) :
    ∀ i, MemLp (v201BirthColumn birth φ a i) 2 μ := by
  intro i
  exact v1113_birth_memLp μ (birth i) (v44PrivateColumn φ a i) D hD (hm i) (hb i)

/-- Instantiate the existing integrated column-energy estimate with
actual birth-supported private columns, even when their unextended
physical coordinates are not bounded outside the birth cells. -/
theorem v201_birth_column_energy {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hm : ∀ i, AEStronglyMeasurable (v201BirthColumn birth φ a i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ a i x‖ ≤ D)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i : Fin n => x ∈ birth i)).card:ℝ) ≤ D)
    (R : Set Ω) (hR : MeasurableSet R) :
    ∑ i : Fin n, ‖v23RestrictL2 μ R hR
      ((v201_birth_column_memLp μ birth φ a D hD hm hb i).toLp (v201BirthColumn birth φ a i))‖^2
      ≤ D^3*(μ R).toReal := by
  classical
  let C : Fin n → Lp (V44Value n) 2 μ := fun i =>
    (v201_birth_column_memLp μ birth φ a D hD hm hb i).toLp (v201BirthColumn birth φ a i)
  have he (i : Fin n) : (fun x => C i x) =ᵐ[μ] v201BirthColumn birth φ a i :=
    MemLp.coeFn_toLp (v201_birth_column_memLp μ birth φ a D hD hm hb i)
  have hcap (i : Fin n) : ∀ᵐ x ∂μ, ‖C i x‖ ≤ D := by
    filter_upwards [he i,hb i] with x hx hbx
    rw [hx]
    by_cases h : x ∈ birth i
    · rw [v201_birth_column_on birth φ a i x h]; exact hbx h
    · rw [v201_birth_column_off birth φ a i x h,norm_zero]; exact hD
  have hzero (i : Fin n) : ∀ᵐ x ∂μ, x ∉ birth i → C i x = 0 := by
    filter_upwards [he i] with x hx h
    rw [hx]
    exact v201_birth_column_off birth φ a i x h
  exact v98_restricted_column_energy μ R hR birth C D hD hcard hcap hzero

end OpenAI086
