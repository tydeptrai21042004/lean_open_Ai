import OpenAI086.Native.OuterLattices
import OpenAI086.Native.OuterKernel
import OpenAI086.PaperProofs.PaperHeightScaleCorrection

/-! Lemma 2.4, p. 5: actual rescaled translates and the one-third grid
assignment. The margin is fixed at 1/6. The multiplicity estimate is
independent of the scale, grid, cell and spatial position. The Gevrey
and cancellation bounds after rescaling are separate obligations.
These are uncompiled proof candidates. -/
noncomputable section
namespace OpenAI086.Native

/-- Every center is in the middle third of a cell in one of the three
actual shifted grids. Work with the integer part of x/r, then use the
three possible offsets. -/
theorem outer_middle_third_cell (r0 : ℝ) (hr : 0 < r0) (n : ℤ) (x : ℝ) :
    ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧ ∃ m : ℤ,
      v41Left (outerShiftedLattice r0 hr k) (n,m) + outerDyadicScale r0 n / 3 ≤ x ∧
      x ≤ v41Left (outerShiftedLattice r0 hr k) (n,m) + 2 * outerDyadicScale r0 n / 3 := by
  let r := outerDyadicScale r0 n
  have hp : 0 < r := outer_dyadic_scale_pos r0 hr n
  let m : ℤ := ⌊x/r⌋
  have hlow : (m : ℝ)*r ≤ x := (le_div_iff₀ hp).mp (Int.floor_le (x/r))
  have hhigh : x < ((m : ℝ)+1)*r := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/r))
  obtain ⟨h0, hshift⟩ := outer_three_offsets r0 hr n
  have hminus : ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧
      (outerShiftedLattice r0 hr k).offset n = -r/3 := by
    rcases hshift with h | h
    · exact ⟨-1, Or.inl rfl, h.2⟩
    · exact ⟨1, Or.inr (Or.inr rfl), h.1⟩
  have hplus : ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧
      (outerShiftedLattice r0 hr k).offset n = r/3 := by
    rcases hshift with h | h
    · exact ⟨1, Or.inr (Or.inr rfl), h.1⟩
    · exact ⟨-1, Or.inl rfl, h.2⟩
  by_cases h1 : x ≤ (m : ℝ)*r + r/3
  · obtain ⟨k,hk,ho⟩ := hminus
    refine ⟨k,hk,m,?_⟩
    change (outerShiftedLattice r0 hr k).offset n + (m : ℝ)*r + r/3 ≤ x ∧
      x ≤ (outerShiftedLattice r0 hr k).offset n + (m : ℝ)*r + 2*r/3
    rw [ho]
    constructor <;> linarith
  · by_cases h2 : x ≤ (m : ℝ)*r + 2*r/3
    · refine ⟨0,Or.inr (Or.inl rfl),m,?_⟩
      change (outerShiftedLattice r0 hr 0).offset n + (m : ℝ)*r + r/3 ≤ x ∧
        x ≤ (outerShiftedLattice r0 hr 0).offset n + (m : ℝ)*r + 2*r/3
      rw [h0]
      constructor <;> linarith
    · obtain ⟨k,hk,ho⟩ := hplus
      refine ⟨k,hk,m,?_⟩
      change (outerShiftedLattice r0 hr k).offset n + (m : ℝ)*r + r/3 ≤ x ∧
        x ≤ (outerShiftedLattice r0 hr k).offset n + (m : ℝ)*r + 2*r/3
      rw [ho]
      constructor <;> linarith

/-- The support of W lies in the common support box of its derivative jets. -/
theorem outer_kernel_support_box (ω φ : ℕ → ℝ → ℝ) (U V X S : ℝ)
    (hω : ∀ k x, U < |x| → ω k x = 0)
    (hφ : ∀ k t, V < |t| → φ k t = 0)
    (hn : outerKernel ω φ X S ≠ 0) : |X| ≤ U ∧ |S| ≤ V := by
  constructor
  · by_contra! h
    apply hn
    have hz : ∀ k, ω k X = 0 := fun k => hω k X h
    simp [outerKernel, hz]
  · by_contra! h
    apply hn
    have hz : ∀ k, φ k S = 0 := fun k => hφ k S h
    simp [outerKernel, hz]

/-- The original W translate in physical coordinates. Its normalization
is exactly the one for r^(-1)w_I = a^(-1)W when r = D*a. -/
def outerRescaledKernel (ω φ : ℕ → ℝ → ℝ) (D a : ℝ) (m : ℤ) (x t : ℝ) : ℂ :=
  (D * outerKernel ω φ (x/a-(m : ℝ)) (t/a) : ℝ)

theorem outer_rescaled_identity (ω φ : ℕ → ℝ → ℝ) (D a r : ℝ)
    (hD : 0 < D) (ha : 0 < a) (hr : r = D*a) (m : ℤ) (x t : ℝ) :
    (r : ℂ)⁻¹ * outerRescaledKernel ω φ D a m x t =
      (a : ℂ)⁻¹ * (outerKernel ω φ (x/a-(m : ℝ)) (t/a) : ℂ) := by
  subst r
  unfold outerRescaledKernel
  push_cast
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp [hDc, hac] <;> ring

/-- All four original progression coordinates are within a(U+3V) of am. -/
theorem outer_progression_near_center (ω φ : ℕ → ℝ → ℝ) (U V D a : ℝ)
    (ha : 0 < a) (m : ℤ) (x t : ℝ)
    (hω : ∀ k x, U < |x| → ω k x = 0)
    (hφ : ∀ k t, V < |t| → φ k t = 0)
    (hn : outerRescaledKernel ω φ D a m x t ≠ 0) (j : Fin 4) :
    |progressionCoordinate x t j - a*(m : ℝ)| ≤ a*(U+3*V) := by
  have hw : outerKernel ω φ (x/a-(m : ℝ)) (t/a) ≠ 0 := by
    intro hz
    apply hn
    simp [outerRescaledKernel,hz]
  obtain ⟨hX,hS⟩ := outer_kernel_support_box ω φ U V _ _ hω hφ hw
  have hx : |x-a*(m : ℝ)| ≤ a*U := by
    have he : x-a*(m : ℝ) = a*(x/a-(m : ℝ)) := by field_simp [ha.ne'] <;> ring
    rw [he,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hX ha.le
  have ht : |t| ≤ a*V := by
    have he : t = a*(t/a) := by field_simp [ha.ne']
    calc
      |t| = |a*(t/a)| := congrArg abs he
      _ = a*|t/a| := by rw [abs_mul,abs_of_pos ha]
      _ ≤ a*V := mul_le_mul_of_nonneg_left hS ha.le
  have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
  have hj0 : 0 ≤ (j.val : ℝ) := by positivity
  change |x+(j.val : ℝ)*t-a*(m : ℝ)| ≤ _
  rw [show x+(j.val : ℝ)*t-a*(m : ℝ) = (x-a*(m : ℝ))+(j.val : ℝ)*t by ring]
  calc
    _ ≤ |x-a*(m : ℝ)|+|(j.val : ℝ)*t| := abs_add_le _ _
    _ = |x-a*(m : ℝ)|+(j.val : ℝ)*|t| := by rw [abs_mul,abs_of_nonneg hj0]
    _ ≤ a*U+3*(a*V) := add_le_add hx (calc
      _ ≤ 3*|t| := mul_le_mul_of_nonneg_right hj (abs_nonneg _)
      _ ≤ 3*(a*V) := mul_le_mul_of_nonneg_left ht (by norm_num))
    _ = _ := by ring

/-- Assign a translate to an actual cell, simultaneously for every x,t
and all four roles, with the paper's positive interior margin c0=1/6.
The choice only uses its center, not the kernel evaluation point. -/
theorem outer_assign_kernel_cell (ω φ : ℕ → ℝ → ℝ) (U V D a r0 : ℝ)
    (ha : 0 < a) (hr : 0 < r0) (n m : ℤ)
    (hscale : outerDyadicScale r0 n = D*a) (hD : 6*(U+3*V) ≤ D)
    (hω : ∀ k x, U < |x| → ω k x = 0)
    (hφ : ∀ k t, V < |t| → φ k t = 0) :
    ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧ ∃ i : ℤ,
      let L := outerShiftedLattice r0 hr k
      let I : V41Cell := (n,i)
      v41Left L I + L.scale n/3 ≤ a*(m : ℝ) ∧
      a*(m : ℝ) ≤ v41Left L I + 2*L.scale n/3 ∧
      ∀ x t, outerRescaledKernel ω φ D a m x t ≠ 0 → ∀ j : Fin 4,
        v41Left L I + (1/6 : ℝ)*L.scale n ≤ progressionCoordinate x t j ∧
        progressionCoordinate x t j ≤ v41Left L I + L.scale n - (1/6 : ℝ)*L.scale n := by
  obtain ⟨k,hk,i,hlo,hhi⟩ := outer_middle_third_cell r0 hr n (a*(m : ℝ))
  refine ⟨k,hk,i,hlo,hhi,?_⟩
  dsimp only
  intro x t hn j
  have hnear := outer_progression_near_center ω φ U V D a ha m x t hω hφ hn j
  have hrad : a*(U+3*V) ≤ outerDyadicScale r0 n/6 := by
    rw [hscale]
    have hh := mul_le_mul_of_nonneg_left hD ha.le
    linarith
  have hb := abs_le.mp (hnear.trans hrad)
  change v41Left (outerShiftedLattice r0 hr k) (n,i) + (1/6 : ℝ)*outerDyadicScale r0 n ≤ _ ∧ _
  constructor <;> linarith [hb.1,hb.2]

/-- The actual multiplicity estimate: finitely many translates with centers
in a cell of length D*a have cardinal at most D+1. This is stronger than
the O_D(1) needed in the paper. It applies to the assignment above. -/
theorem outer_translate_multiplicity (a D l : ℝ) (ha : 0 < a) (hD : 0 ≤ D)
    (F : Finset ℤ) (hF : ∀ m ∈ F, l ≤ a*(m : ℝ) ∧ a*(m : ℝ) ≤ l+D*a) :
    (F.card : ℝ) ≤ D+1 := by
  have hsub : F ⊆ Finset.Icc (Int.ceil (l/a)) (Int.floor (l/a+D)) := by
    intro m hm
    obtain ⟨hl,hu⟩ := hF m hm
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      apply (div_le_iff₀ ha).mpr
      simpa [mul_comm] using hl
    · apply Int.le_floor.mpr
      have hh : (m : ℝ) ≤ (l+D*a)/a := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hu)
      have he : (l+D*a)/a = l/a+D := by field_simp [ha.ne']
      simpa only [he] using hh
  calc
    _ ≤ ((Finset.Icc (Int.ceil (l/a)) (Int.floor (l/a+D))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ l/a+D-l/a+1 := v31_real_interval_integer_count _ _ (by linarith)
    _ = _ := by ring

end OpenAI086.Native
#print axioms OpenAI086.Native.outer_assign_kernel_cell
#print axioms OpenAI086.Native.outer_translate_multiplicity
