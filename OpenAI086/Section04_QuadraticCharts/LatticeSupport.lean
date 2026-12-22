import OpenAI086.Compat
import OpenAI086.Section04_QuadraticCharts.ChartTranslation
import OpenAI086.PaperProofs.PaperHeightScaleCorrection

/-! V116: concrete lattice support for the chart sums (Definition 4.1,
Lemma 4.3). The support is centered at the actual horizontal point, not
at the origin; no bound on the real frequency parameters is required.
Source proof candidates: kernel verification pending. -/
namespace OpenAI086

/-- Integer lattice points in a box about an arbitrary real center. -/
noncomputable def v116LatticeBox {d : ℕ} (x : Fin d → ℝ) (R : ℝ) :
    Finset (Fin d → ℤ) := by
  classical
  exact Fintype.piFinset (fun i => Finset.Icc (Int.ceil (x i-R)) (Int.floor (x i+R)))

theorem v116_mem_lattice_box {d : ℕ} (x : Fin d → ℝ) (R : ℝ)
    (n : Fin d → ℤ) : n ∈ v116LatticeBox x R ↔
      ∀ i, |x i-(n i:ℝ)| ≤ R := by
  classical
  unfold v116LatticeBox
  rw [Fintype.mem_piFinset]
  constructor
  · intro h i
    have h' := Finset.mem_Icc.mp (h i)
    have h1 := Int.ceil_le.mp h'.1
    have h2 := Int.le_floor.mp h'.2
    rw [abs_le]
    constructor <;> linarith
  · intro h i
    have h' := abs_le.mp (h i)
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith),
      Int.le_floor.mpr (by linarith)⟩

/-- Uniform local lattice count, including the dimension-zero chart. -/
theorem v116_lattice_box_card {d : ℕ} (x : Fin d → ℝ) (R : ℝ)
    (hR : 0 ≤ R) : ((v116LatticeBox x R).card:ℝ) ≤ (2*R+1)^d := by
  classical
  unfold v116LatticeBox
  rw [Fintype.card_piFinset]
  push_cast
  calc
    _ ≤ ∏ _i : Fin d, (2*R+1) := by
      apply Finset.prod_le_prod₀
      · intro i _; positivity
      · intro i _
        have h := v31_real_interval_integer_count (x i-R) (x i+R) (by linarith)
        linarith
    _ = _ := by simp

/-- One box covers both amplitudes after translating the lattice index. -/
theorem v116_common_lattice_support {d : ℕ} (x r : Fin d → ℝ) (R : ℝ)
    (n : Fin d → ℤ) (hr : ∀ i, |r i| ≤ 1)
    (h : (∀ i, |x i-(n i:ℝ)| ≤ R) ∨
      (∀ i, |x i-(n i:ℝ)+r i| ≤ R)) :
    n ∈ v116LatticeBox x (R+1) := by
  apply (v116_mem_lattice_box x (R+1) n).mpr
  intro i
  rcases h with h | h
  · linarith [h i]
  · have ht := v24_abs_sub_le (x i-(n i:ℝ)+r i) (r i)
    rw [show x i-(n i:ℝ)+r i-r i = x i-(n i:ℝ) by ring] at ht
    linarith [h i, hr i]

/-- The actual horizontal chart summand, with unrestricted frequency x
and the real matrix representing the rational matrix C of the paper. -/
noncomputable def v116HorizontalTerm {d : ℕ} (C : Fin d → Fin d → ℝ)
    (χ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (n : Fin d → ℤ) : ℂ :=
  χ (fun i => x i-(n i:ℝ)) *
    v115Phase (∑ i, ∑ j, x i*C i j*(x j-(n j:ℝ)))

/-- The genuine lattice sum in the chart definition is finite at every
point. The support hypothesis is the box support in Definition 4.1. -/
theorem v116_horizontal_sum_finite {d : ℕ} (C : Fin d → Fin d → ℝ)
    (χ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (R : ℝ)
    (hs : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ R) :
    (∑' n : Fin d → ℤ, v116HorizontalTerm C χ x n) =
      ∑ n ∈ v116LatticeBox x R, v116HorizontalTerm C χ x n := by
  classical
  apply tsum_eq_sum
  intro n hn
  have hz : χ (fun i => x i-(n i:ℝ)) = 0 := by
    by_contra h
    exact hn ((v116_mem_lattice_box x R n).mpr (hs _ h))
  simp [v116HorizontalTerm, hz]

/-- Supremum estimate for the genuine lattice sum, with no dependence
on the magnitude of x or on the entries of the phase matrix. -/
theorem v116_horizontal_sum_bound {d : ℕ} (C : Fin d → Fin d → ℝ)
    (χ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (R U : ℝ)
    (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hs : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ R)
    (hu : ∀ y, ‖χ y‖ ≤ U) :
    ‖∑' n : Fin d → ℤ, v116HorizontalTerm C χ x n‖ ≤ (2*R+1)^d*U := by
  rw [v116_horizontal_sum_finite C χ x R hs]
  calc
    _ ≤ ∑ n ∈ v116LatticeBox x R, ‖v116HorizontalTerm C χ x n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ v116LatticeBox x R, U := by
      apply Finset.sum_le_sum
      intro n _
      rw [v116HorizontalTerm, norm_mul, v115_phase_norm, mul_one]
      exact hu _
    _ = ((v116LatticeBox x R).card:ℝ)*U := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (v116_lattice_box_card x R hR) hU

/-- Full ordinary quadratic phase times the actual horizontal sum. -/
noncomputable def v116ChartAtom {d : ℕ} (lam β : ℝ) (θ : Fin d → ℝ)
    (C : Fin d → Fin d → ℝ) (χ : (Fin d → ℝ) → ℂ) (y : ℝ) : ℂ :=
  v115Phase (lam*y^2+β*y) *
    (∑' n : Fin d → ℤ, v116HorizontalTerm C χ (fun i => θ i*y) n)

theorem v116_chart_atom_bound {d : ℕ} (lam β : ℝ) (θ : Fin d → ℝ)
    (C : Fin d → Fin d → ℝ) (χ : (Fin d → ℝ) → ℂ) (R U : ℝ)
    (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hs : ∀ y, χ y ≠ 0 → ∀ i, |y i| ≤ R)
    (hu : ∀ y, ‖χ y‖ ≤ U) (y : ℝ) :
    ‖v116ChartAtom lam β θ C χ y‖ ≤ (2*R+1)^d*U := by
  unfold v116ChartAtom
  rw [norm_mul, v115_phase_norm, one_mul]
  exact v116_horizontal_sum_bound C χ _ R U hR hU hs hu

end OpenAI086
