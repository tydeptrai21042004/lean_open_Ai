import OpenAI086.Compat
import OpenAI086.Section09_SparseCounting.SparseAssembly
import OpenAI086.Section04_QuadraticCharts.LatticeSupport

/-! V123: common fine-grid rounding and perturbation budgets for p.82.
The transport of every tuple and its witnesses to a relaxed data record
is still required; these lemmas do not assert that transport. -/
namespace OpenAI086

noncomputable def v123Round (h x : ℝ) : ℝ := 6*h*(Int.floor (x/(6*h)):ℝ)

/-- The multiple of six ensures divisions by 1, 2 and 3 remain on the grid. -/
theorem v123_round_error (h x : ℝ) (hh : 0 < h) :
    |v123Round h x-x| ≤ 6*h := by
  have hp : 0 < 6*h := by positivity
  have ha := (le_div_iff₀ hp).mp (Int.floor_le (x/(6*h)))
  have hb := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/(6*h)))
  unfold v123Round
  rw [abs_le]
  constructor <;> nlinarith only [ha,hb,hh]

theorem v123_round_divisible (h x : ℝ) (a : ℤ) (ha : a ∣ (6:ℤ)) (ha0 : a ≠ 0) :
    ∃ z : ℤ, v123Round h x = (a:ℝ)*h*(z:ℝ) := by
  obtain ⟨k,hk⟩ := ha
  refine ⟨k*Int.floor (x/(6*h)),?_⟩
  have hk' : (6:ℝ) = (a:ℝ)*(k:ℝ) := by exact_mod_cast hk
  unfold v123Round
  push_cast
  rw [hk']
  ring

/-- Uniform perturbation for all bounded shift indices at once. -/
theorem v123_shift_error {d : ℕ} (n : Fin d → ℤ) (ζ ζ' : Fin d → ℝ)
    (Q e : ℝ) (hQ : 0 ≤ Q) (he : 0 ≤ e) (hn : v116ShiftBound n Q)
    (hz : ∀ j, |ζ' j-ζ j| ≤ e) :
    |v116Shift n ζ'-v116Shift n ζ| ≤ (d:ℝ)*Q*e := by
  have heq : v116Shift n ζ'-v116Shift n ζ = ∑ j, (n j:ℝ)*(ζ' j-ζ j) := by
    simp only [v116Shift,mul_sub,Finset.sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ j, |(n j:ℝ)*(ζ' j-ζ j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, Q*e := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hn j) (hz j) (abs_nonneg _) hQ
    _ = _ := by simp; ring

/-- The strict separation margin survives rounding. -/
theorem v123_separation_margin (x x' s s' y y' Sig R e E : ℝ)
    (hSig : 0 < Sig) (hR : 0 < R)
    (hx : |x'-x| ≤ e) (hy : |y'-y| ≤ e) (hs : |s'-s| ≤ E)
    (hsep : Sig*R < |x-y+s|) (hbudget : 2*e+E ≤ Sig*R/2) :
    Sig/2*R < |x'-y'+s'| := by
  have h1 := abs_le.mp hx
  have h2 := abs_le.mp hy
  have h3 := abs_le.mp hs
  have hdiff : |(x-y+s)-(x'-y'+s')| ≤ 2*e+E := by
    rw [abs_le]
    constructor <;> linarith
  have ht := abs_add_le (x'-y'+s') ((x-y+s)-(x'-y'+s'))
  rw [show x'-y'+s'+(x-y+s-(x'-y'+s'))=x-y+s by ring] at ht
  linarith

/-- Annular witnesses survive with the manuscript's relaxed constants. -/
theorem v123_annular_margin (z z' μ ν R : ℝ)
    (hμ : 0 < μ) (hν : μ ≤ ν) (hR : 0 < R)
    (hlo : μ*R ≤ z) (hhi : z ≤ ν*R) (he : |z'-z| ≤ μ*R/2) :
    μ/2*R ≤ z' ∧ z' ≤ 2*ν*R := by
  have h := abs_le.mp he
  constructor <;> nlinarith only [h.1,h.2,hlo,hhi,mul_nonneg (sub_nonneg.mpr hν) hR.le,mul_pos hμ hR]

/-- Absolute annular margin, with either sign as required by Lemma 9.1(4). -/
theorem v203_abs_annular_margin (z z' μ ν R : ℝ)
    (hμ : 0 < μ) (hν : μ ≤ ν) (hR : 0 < R)
    (hlo : μ*R ≤ |z|) (hhi : |z| ≤ ν*R) (he : |z'-z| ≤ μ*R/2) :
    μ/2*R ≤ |z'| ∧ |z'| ≤ 2*ν*R := by
  have ha := abs_add_le z (z'-z)
  rw [show z+(z'-z)=z' by ring] at ha
  have hb := v24_abs_sub_le z' (z'-z)
  rw [show z'-(z'-z)=z by ring] at hb
  constructor <;> nlinarith only [ha,hb,hlo,hhi,he,
    mul_nonneg (sub_nonneg.mpr hν) hR.le, mul_pos hμ hR]

/-- The original wide gap implies the narrower gap after perturbation.
The margins here are [μR/100,100νR] in original units. -/
theorem v123_gap_margin (x x' μ ν R : ℝ)
    (hμ : 0 < μ) (hν : μ ≤ ν) (hR : 0 < R)
    (hgap : ¬ (μ*R/1000 ≤ |x| ∧ |x| ≤ 1000*ν*R))
    (he : |x'-x| ≤ μ*R/1000) :
    ¬ (μ*R/100 ≤ |x'| ∧ |x'| ≤ 100*ν*R) := by
  intro h
  apply hgap
  have ht := abs_add_le x (x'-x)
  rw [show x+(x'-x)=x' by ring] at ht
  have hu := v24_abs_sub_le x' (x'-x)
  rw [show x'-(x'-x)=x by ring] at hu
  constructor <;> nlinarith only [h.1,h.2,he,ht,hu,mul_pos hμ hR,mul_nonneg (sub_nonneg.mpr hν) hR.le]

end OpenAI086
