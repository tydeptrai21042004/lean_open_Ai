import OpenAI086.PaperProofs.PaperStoppingPartition
import OpenAI086.Versioned.PaperV54StageRefit
import OpenAI086.Versioned.PaperV47StoppingBudget
import OpenAI086.Versioned.PaperV50StageProjectionBridge
import OpenAI086.Versioned.PaperV46CompressionAssembly
import OpenAI086.Versioned.PaperV49ErrorRows
import OpenAI086.PaperProofs.PaperConcreteRestrictions
import OpenAI086.Versioned.PaperV44PrivateRefit
import OpenAI086.Versioned.PaperV48RestartCutoff
import OpenAI086.Versioned.PaperV56Lemma32

/-! V98, Lemma 3.4 p.12: derive the integrated pathwise column-energy
budget in the real Bochner L² space. V49 assumed this budget as hpathwise.
Here it follows from the original birth-cell support and multiplicity
bound. This does not construct the stopping anchors or the full
compression theorem. All new declarations are uncompiled candidates. -/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The actual L² norm is its squared integral, not a proxy energy. -/
theorem v98_L2_norm_sq_integral {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) (z : Lp H 2 μ) :
    ‖z‖^2 = ∫ x, ‖z x‖^2 ∂μ := by
  have hi : Integrable (fun x => inner ℂ (z x) (z x)) μ := by
    first | exact L2.integrable_inner z z | exact L2.integrable_inner ℂ z z | exact?
  calc
    ‖z‖^2 = (inner ℂ z z).re := by simp [inner_self_eq_norm_sq_to_K]
    _ = (∫ x, inner ℂ (z x) (z x) ∂μ).re := by rw [MeasureTheory.L2.inner_def]
    _ = ∫ x, (inner ℂ (z x) (z x)).re ∂μ := (integral_re hi).symm
    _ = _ := by apply integral_congr_ae; filter_upwards [] with x; simp [inner_self_eq_norm_sq_to_K]

/-- The pointwise budget permits an arbitrary number of labels off the
current path. Only the cardinality of labels born at this point appears. -/
theorem v98_column_pointwise {Label H : Type*} [Fintype Label]
    [NormedAddCommGroup H] (A : Finset Label) (v : Label → H) (D : ℝ)
    (hD : 0 ≤ D) (hcard : (A.card : ℝ) ≤ D)
    (hcap : ∀ l ∈ A, ‖v l‖ ≤ D) (hzero : ∀ l ∉ A, v l = 0) :
    (∑ l, ‖v l‖^2) ≤ D^3 := by
  classical
  have hs : (∑ l, ‖v l‖^2) = ∑ l ∈ A, ‖v l‖^2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ A)
    intro l _ hl
    simp [hzero l hl]
  rw [hs]
  calc
    _ ≤ ∑ _l ∈ A, D^2 := by
      apply Finset.sum_le_sum
      intro l hl
      have hh := hcap l hl
      nlinarith [norm_nonneg (v l), mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ D+‖v l‖ by positivity)]
    _ = (A.card : ℝ)*D^2 := by simp
    _ ≤ D*D^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg D)
    _ = _ := by ring

/-- Integrated energy of the actual restrictions of birth-supported
columns. μ is the finite measure on the ambient root J. The estimate
is independent of the number of labels and of the spatial depth. -/
theorem v98_restricted_column_energy {Ω H Label : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Label]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Set Ω) (hR : MeasurableSet R) (birth : Label → Set Ω)
    (φ : Label → Lp H 2 μ) (D : ℝ) (hD : 0 ≤ D)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun l : Label => x ∈ birth l)).card : ℝ) ≤ D)
    (hcap : ∀ l, ∀ᵐ x ∂μ, ‖φ l x‖ ≤ D)
    (hzero : ∀ l, ∀ᵐ x ∂μ, x ∉ birth l → φ l x = 0) :
    (∑ l, ‖v23RestrictL2 μ R hR (φ l)‖^2) ≤ D^3*(μ R).toReal := by
  classical
  let g : Label → Lp H 2 μ := fun l => v23RestrictL2 μ R hR (φ l)
  have hg (l : Label) : (fun x => g l x) =ᵐ[μ] R.indicator (fun x => φ l x) :=
    v23_restrict_ae μ R hR (φ l)
  have hi (l : Label) : Integrable (fun x => ‖g l x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (g l)).1).mp (Lp.memLp (g l))
  have hp : ∀ᵐ x ∂μ, (∑ l, ‖g l x‖^2) ≤ R.indicator (fun _ => D^3) x := by
    filter_upwards [hcard, ae_all_iff.mpr hcap, ae_all_iff.mpr hzero, ae_all_iff.mpr hg] with x hc hb hz he
    by_cases hx : x ∈ R
    · rw [Set.indicator_of_mem hx]
      apply v98_column_pointwise (Finset.univ.filter (fun l => x ∈ birth l)) (fun l => g l x) D hD hc
      · intro l _
        rw [he l, Set.indicator_of_mem hx]
        exact hb l
      · intro l hl
        rw [he l, Set.indicator_of_mem hx]
        apply hz l
        simpa using hl
    · rw [Set.indicator_of_notMem hx]
      have hh (l : Label) : g l x = 0 := by rw [he l, Set.indicator_of_notMem hx]
      simp [hh]
  have hsum : Integrable (fun x => ∑ l, ‖g l x‖^2) μ := integrable_finset_sum _ (fun l _ => hi l)
  have hconst : Integrable (R.indicator (fun _ : Ω => D^3)) μ := (integrable_const _).indicator hR
  have hh := integral_mono_ae hsum hconst hp
  rw [integral_finset_sum _ (fun l _ => hi l), integral_indicator hR, integral_const] at hh
  simp only [Measure.real, smul_eq_mul, mul_comm] at hh
  change (∑ l, ‖g l‖^2) ≤ D^3*(μ R).toReal
  simp_rw [v98_L2_norm_sq_integral μ]
  exact hh

/-- The coefficient-error estimate of the paper now uses the actual
column restrictions. Neither a global label-count nor the integrated
column-energy premise of V49 occurs here. -/
theorem v98_actual_anchor_error_rows {Ω H Label Row : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Label] [Fintype Row]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (birth : Label → Set Ω) (φ : Label → Lp H 2 μ)
    (B : (r : Row) → Lp H 2 μ →L[ℂ] Y r) (err : Row → Label → ℂ)
    (τ a D : ℝ) (hD : 0 ≤ D)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun l : Label => x ∈ birth l)).card : ℝ) ≤ D)
    (hcap : ∀ l, ∀ᵐ x ∂μ, ‖φ l x‖ ≤ D)
    (hzero : ∀ l, ∀ᵐ x ∂μ, x ∉ birth l → φ l x = 0)
    (hsmall : ∀ r, (∑ l, ‖err r l‖^2) ≤ (τ*a)^2)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2) :
    (∑ r, ‖B r (∑ l, err r l • v23RestrictL2 μ R hR (φ l))‖^2) ≤
      τ^2*a^2*D^3*(μ R).toReal := by
  exact v49_anchor_error_rows B (fun l => v23RestrictL2 μ R hR (φ l)) err τ a D _
    hsmall hrow (v98_restricted_column_energy μ R hR birth φ D hD hcard hcap hzero)

end OpenAI086
#print axioms OpenAI086.v98_restricted_column_energy
#print axioms OpenAI086.v98_actual_anchor_error_rows

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- V99: a restriction to the row cell is unchanged by first restricting
 to the attempt root. This is equality in the actual Bochner L². -/
theorem v99_restrict_nested {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) (u R : Set Ω) (hu : MeasurableSet u) (hR : MeasurableSet R)
    (hsub : u ⊆ R) (z : Lp H 2 μ) :
    v23RestrictL2 μ u hu (v23RestrictL2 μ R hR z) = v23RestrictL2 μ u hu z := by
  apply Lp.ext
  filter_upwards [v23_restrict_ae μ u hu (v23RestrictL2 μ R hR z),
    v23_restrict_ae μ R hR z, v23_restrict_ae μ u hu z] with x h1 h2 h3
  rw [h1,h3]
  by_cases hx : x ∈ u
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2, Set.indicator_of_mem (hsub hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- A Bessel row supported in u cannot distinguish an ambient column
from its restriction to the attempt root containing u. -/
theorem v99_row_root_locality {Ω H Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (μ : Measure Ω) (u R : Set Ω) (hu : MeasurableSet u) (hR : MeasurableSet R)
    (hsub : u ⊆ R) (B : Lp H 2 μ →L[ℂ] Y)
    (hlocal : ∀ z, B (v23RestrictL2 μ u hu z) = B z) (z : Lp H 2 μ) :
    B (v23RestrictL2 μ R hR z) = B z := by
  calc
    _ = B (v23RestrictL2 μ u hu (v23RestrictL2 μ R hR z)) := (hlocal _).symm
    _ = B (v23RestrictL2 μ u hu z) := congrArg B (v99_restrict_nested μ u R hu hR hsub z)
    _ = _ := hlocal z

/-- V99: coefficient synthesis at the row and at its last anchor gives
exactly the row error estimated in V98. The local representations and
coefficient-motion estimate still need to be supplied by the complete
anchor construction. -/
theorem v99_actual_row_decomposition {Ω H Label Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Label]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (μ : Measure Ω) (u R : Set Ω) (hu : MeasurableSet u) (hR : MeasurableSet R)
    (hsub : u ⊆ R) (B : Lp H 2 μ →L[ℂ] Y)
    (hlocal : ∀ z, B (v23RestrictL2 μ u hu z) = B z)
    (φ : Label → Lp H 2 μ) (c d : Label → ℂ) (actual anchor : Lp H 2 μ)
    (hc : v23RestrictL2 μ u hu actual = ∑ v, c v • v23RestrictL2 μ u hu (φ v))
    (hd : v23RestrictL2 μ u hu anchor = ∑ v, d v • v23RestrictL2 μ u hu (φ v)) :
    B actual = B anchor + B (∑ v, (c v-d v) • v23RestrictL2 μ R hR (φ v)) := by
  have h1 : B actual = ∑ v, c v • B (φ v) := by
    rw [← hlocal actual, hc, map_sum]
    simp only [map_smul, hlocal]
  have h2 : B anchor = ∑ v, d v • B (φ v) := by
    rw [← hlocal anchor, hd, map_sum]
    simp only [map_smul, hlocal]
  rw [h1,h2,map_sum]
  simp only [map_smul, v99_row_root_locality μ u R hu hR hsub B hlocal, sub_smul,
    Finset.sum_sub_distrib]
  abel

end OpenAI086
#print axioms OpenAI086.v99_actual_row_decomposition

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- V100: combine the actual local row decomposition with the birth-label
energy estimate. The remaining anchor-energy hypothesis is exactly the
bound to be supplied by nested-prefix products on stopping partitions.
No separate coefficient-error row-energy premise is required. -/
theorem v100_attempt_actual_rows {Ω H Label Row : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Label] [Fintype Row]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (u : Row → Set Ω) (hu : ∀ r, MeasurableSet (u r)) (hsub : ∀ r, u r ⊆ R)
    (birth : Label → Set Ω) (φ : Label → Lp H 2 μ)
    (B : (r : Row) → Lp H 2 μ →L[ℂ] Y r)
    (c d : Row → Label → ℂ) (actual anchor : Row → Lp H 2 μ)
    (g : Lp H 2 μ) (τ a D U : ℝ) (hD : 0 ≤ D)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun l : Label => x ∈ birth l)).card : ℝ) ≤ D)
    (hcap : ∀ l, ∀ᵐ x ∂μ, ‖φ l x‖ ≤ D)
    (hzero : ∀ l, ∀ᵐ x ∂μ, x ∉ birth l → φ l x = 0)
    (hsmall : ∀ r, (∑ l, ‖c r l - d r l‖^2) ≤ (τ*a)^2)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2)
    (hlocal : ∀ r z, B r (v23RestrictL2 μ (u r) (hu r) z) = B r z)
    (hc : ∀ r, v23RestrictL2 μ (u r) (hu r) (actual r) =
      ∑ l, c r l • v23RestrictL2 μ (u r) (hu r) (φ l))
    (hd : ∀ r, v23RestrictL2 μ (u r) (hu r) (anchor r) =
      ∑ l, d r l • v23RestrictL2 μ (u r) (hu r) (φ l))
    (hanchor : (∑ r, ‖B r (anchor r)‖^2) ≤ U * ‖v23RestrictL2 μ R hR g‖^2) :
    (∑ r, ‖B r (actual r)‖^2) ≤
      2*U*‖v23RestrictL2 μ R hR g‖^2 + 2*τ^2*a^2*D^3*(μ R).toReal := by
  let e : (r : Row) → Y r := fun r =>
    B r (∑ l, (c r l-d r l) • v23RestrictL2 μ R hR (φ l))
  have he : (∑ r, ‖e r‖^2) ≤ τ^2*a^2*D^3*(μ R).toReal :=
    v98_actual_anchor_error_rows μ R hR birth φ B (fun r l => c r l-d r l)
      τ a D hD hcard hcap hzero hsmall hrow
  have hsplit (r : Row) : B r (actual r) = B r (anchor r) + e r :=
    v99_actual_row_decomposition μ (u r) R (hu r) hR (hsub r) (B r)
      (hlocal r) φ (c r) (d r) (actual r) (anchor r) (hc r) (hd r)
  simp_rw [hsplit]
  calc
    _ ≤ 2*(∑ r, ‖B r (anchor r)‖^2)+2*(∑ r, ‖e r‖^2) :=
      v46_row_split (fun r => B r (anchor r)) e
    _ ≤ 2*(U*‖v23RestrictL2 μ R hR g‖^2)+2*(τ^2*a^2*D^3*(μ R).toReal) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hanchor (by norm_num))
        (mul_le_mul_of_nonneg_left he (by norm_num))
    _ = _ := by ring

end OpenAI086
#print axioms OpenAI086.v100_attempt_actual_rows

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- V101: derive the squared anchor-row estimate from the actual nested
stage spans. The one-step refinement identity remains a premise; a
separate anchor-energy inequality is no longer needed. -/
theorem v101_stage_anchor_energy {Ω H Atom Label Row : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Atom] [Fintype Label]
    [Fintype Row] {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    [∀ r, NormedSpace ℂ (Y r)] {T : ℕ}
    (μ : Measure Ω)
    (columns : V50ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (hrefine : V50OneStepRefinement μ columns)
    (m : ℕ) (N : Row → Fin (T+1))
    (B : (r : Row) → Lp H 2 μ →L[ℂ] Y r)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2) (x : Lp H 2 μ) :
    (∑ r, ‖B r (v50AnchorOrderedProduct μ columns hcolumns (N r) m x)‖^2) ≤
      (v20PaperL T)^(2*m)*‖x‖^2 := by
  have h := v22_submodule_prefix (𝕜 := ℂ) (m := m)
    (v50AnchorStageFamily μ columns hcolumns)
    (fun layer a b hab => v50_anchor_stage_family_nested μ columns hcolumns hrefine layer a b hab)
    N (fun r => (B r).toLinearMap.toAddMonoidHom) hrow x
  change Real.sqrt (∑ r, ‖B r (v50AnchorOrderedProduct μ columns hcolumns (N r) m x)‖^2) ≤ _ at h
  have hn : 0 ≤ ∑ r, ‖B r (v50AnchorOrderedProduct μ columns hcolumns (N r) m x)‖^2 :=
    Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hL : 0 ≤ (v20PaperL T)^m*‖x‖ :=
    mul_nonneg (pow_nonneg (v21_paper_L_nonneg T) m) (norm_nonneg _)
  have hs : (Real.sqrt (∑ r, ‖B r (v50AnchorOrderedProduct μ columns hcolumns (N r) m x)‖^2))^2 ≤
      ((v20PaperL T)^m*‖x‖)^2 := by
    simpa only [pow_two] using (mul_le_mul h h (Real.sqrt_nonneg _) hL)
  rw [Real.sq_sqrt hn, mul_pow, ← pow_mul] at hs
  simpa [Nat.mul_comm] using hs

/-- The V100 attempt estimate with its anchor-energy hypothesis discharged
by V101. The local synthesis, coefficient motion, and stage refinement
conditions must still be produced by the spatial stopping construction. -/
theorem v101_attempt_stage_rows {Ω H Atom Label Row : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Atom] [Fintype Label]
    [Fintype Row] {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    [∀ r, NormedSpace ℂ (Y r)] {T : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (u : Row → Set Ω) (hu : ∀ r, MeasurableSet (u r)) (hsub : ∀ r, u r ⊆ R)
    (birth : Label → Set Ω) (φ : Label → Lp H 2 μ)
    (B : (r : Row) → Lp H 2 μ →L[ℂ] Y r)
    (c d : Row → Label → ℂ) (actual : Row → Lp H 2 μ)
    (g : Lp H 2 μ) (τ a D : ℝ) (hD : 0 ≤ D)
    (columns : V50ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := Label))
    (hcolumns : ∀ generation layer atom label,
      MemLp (columns generation layer atom label) 2 μ)
    (hrefine : V50OneStepRefinement μ columns) (m : ℕ) (N : Row → Fin (T+1))
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun l : Label => x ∈ birth l)).card : ℝ) ≤ D)
    (hcap : ∀ l, ∀ᵐ x ∂μ, ‖φ l x‖ ≤ D)
    (hzero : ∀ l, ∀ᵐ x ∂μ, x ∉ birth l → φ l x = 0)
    (hsmall : ∀ r, (∑ l, ‖c r l - d r l‖^2) ≤ (τ*a)^2)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2)
    (hlocal : ∀ r z, B r (v23RestrictL2 μ (u r) (hu r) z) = B r z)
    (hc : ∀ r, v23RestrictL2 μ (u r) (hu r) (actual r) =
      ∑ l, c r l • v23RestrictL2 μ (u r) (hu r) (φ l))
    (hd : ∀ r, v23RestrictL2 μ (u r) (hu r)
      (v50AnchorOrderedProduct μ columns hcolumns (N r) m (v23RestrictL2 μ R hR g)) =
      ∑ l, d r l • v23RestrictL2 μ (u r) (hu r) (φ l)) :
    (∑ r, ‖B r (actual r)‖^2) ≤
      2*(v20PaperL T)^(2*m)*‖v23RestrictL2 μ R hR g‖^2 +
        2*τ^2*a^2*D^3*(μ R).toReal := by
  exact v100_attempt_actual_rows μ R hR u hu hsub birth φ B c d actual
    (fun r => v50AnchorOrderedProduct μ columns hcolumns (N r) m (v23RestrictL2 μ R hR g))
    g τ a D ((v20PaperL T)^(2*m)) hD hcard hcap hzero hsmall hrow hlocal hc hd
    (v101_stage_anchor_energy μ columns hcolumns hrefine m N B hrow (v23RestrictL2 μ R hR g))

end OpenAI086
#print axioms OpenAI086.v101_stage_anchor_energy
#print axioms OpenAI086.v101_attempt_stage_rows

/-! V103: sum the actual attempt row estimates over unique row owners,
then over the size segments as in pp.12–13. This uses the actual row
energies as input and is conditional on construction of the packing
budgets and row assignments; it does not establish those constructions. -/
namespace OpenAI086
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Once each attempt's row bound has been derived, sum the row energies
without counting any row twice. The two packing hypotheses concern
restricted representative energy and length-weighted stopping averages. -/
theorem v103_attempt_owner_sum {Row Attempt : Type*} [Fintype Row] [Fintype Attempt]
    (owner : Row → Attempt) (cost : Row → ℝ) (energy mass : Attempt → ℝ)
    (U D E M : ℝ) (hU : 0 ≤ U) (hD : 2 ≤ D)
    (hE : (∑ i, energy i) ≤ 2*E) (hM : (∑ i, mass i) ≤ 2*M)
    (hrow : ∀ i, (∑ r ∈ Finset.univ.filter (fun r => owner r = i), cost r) ≤
      2*U*energy i+2*(D⁻¹)^20*D^3*mass i) :
    (∑ r, cost r) ≤ 4*U*E+4*(D⁻¹)^20*D^3*M := by
  classical
  rw [← v46_sum_by_owner owner cost]
  calc
    _ ≤ ∑ i, (2*U*energy i+2*(D⁻¹)^20*D^3*mass i) :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ = 2*U*(∑ i, energy i)+2*(D⁻¹)^20*D^3*(∑ i, mass i) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2*U*(2*E)+2*(D⁻¹)^20*D^3*(2*M) := add_le_add
      (mul_le_mul_of_nonneg_left hE (by positivity))
      (mul_le_mul_of_nonneg_left hM (by positivity))
    _ = _ := by ring

/-- Assemble the two levels of actual row ownership. No bound on the
number of segments, attempts or rows occurs in the conclusion. The
segment-level budgets are precisely the still-open spatial construction
in Lemma 3.4, not additional axioms of Lean. -/
theorem v103_global_owned_rows {K : Type*} [Fintype K]
    (Row Attempt : K → Type*) [∀ k, Fintype (Row k)] [∀ k, Fintype (Attempt k)]
    (owner : ∀ k, Row k → Attempt k) (cost : ∀ k, Row k → ℝ)
    (energy mass : ∀ k, Attempt k → ℝ) (rep avg : K → ℝ)
    (D L U Z : ℝ) (hD : 2 ≤ D) (hU : 0 ≤ U)
    (hrep : (∑ k, rep k) ≤ (8*D⁻¹^2+L)*Z^2)
    (havg : (∑ k, avg k) ≤ (16/3)*Z^2)
    (hE : ∀ k, (∑ i, energy k i) ≤ 2*rep k)
    (hM : ∀ k, (∑ i, mass k i) ≤ 2*avg k)
    (hrow : ∀ k i, (∑ r ∈ Finset.univ.filter (fun r => owner k r = i), cost k r) ≤
      2*U*energy k i+2*(D⁻¹)^20*D^3*mass k i) :
    (∑ k, ∑ r, cost k r) ≤ (4*U*(8*D⁻¹^2+L)+(64/3)*(D⁻¹)^17)*Z^2 := by
  classical
  apply v46_global_compression_budget (fun k => ∑ r, cost k r) rep avg D L U Z hD hU hrep havg
  intro k
  exact v103_attempt_owner_sum (owner k) (cost k) (energy k) (mass k) U D
    (rep k) (avg k) hU hD (hE k) (hM k) (hrow k)

end OpenAI086
#print axioms OpenAI086.v103_attempt_owner_sum
#print axioms OpenAI086.v103_global_owned_rows

/-! V109: actual size-segment cut masks, local ambient-measure refit bounds,
and the logarithmic energy bridge. The finite spatial cut geometry and
private-coordinate synthesis inequalities are explicit hypotheses. -/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators

section V109Local
variable {Ω H I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype I]

/-- Normalized L¹ average over a cut atom, in the common ambient measure. -/
def v109Average (μ : Measure Ω) (A : Set Ω) (z : Lp H 2 μ) : ℝ :=
  (∫ x in A, ‖z x‖ ∂μ) / (μ A).toReal

/-- The local projection bound in the *ambient* L² space. The two synthesis
bounds are precisely the private-coordinate bounds of Lemma 3.2, allowing
zero columns for inactive labels. No normalized/ambient refit equality or
local projection estimate is assumed. -/
theorem v109_ambient_refit_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Set Ω) (hA : MeasurableSet A) (hmass : 0 < (μ A).toReal)
    (φ : I → Ω → H) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (hs : ∀ i x, x ∉ A → φ i x = 0) (z : Lp H 2 μ)
    (D : ℝ) (hD : 0 < D) (b : (I → ℂ) → ℝ) (hb : ∀ c, 0 ≤ b c)
    (hbounds : ∀ c, ∀ᵐ x ∂μ, x ∈ A →
      (b c)^2/D^2 ≤ ‖∑ i, c i • φ i x‖^2 ∧
      ‖∑ i, c i • φ i x‖ ≤ D*Real.sqrt D*b c) :
    ∀ᵐ x ∂μ, x ∈ A → ‖v44Projection (v44L2Columns μ φ hφ) z x‖ ≤
      D^5*v109Average μ A z := by
  classical
  let g := v44Projection (v44L2Columns μ φ hφ) z
  obtain ⟨c,hc⟩ := v44_projection_repr (v44L2Columns μ φ hφ) z
  have he := v44_l2_sum_ae μ φ hφ c
  rw [hc] at he
  let U := D*Real.sqrt D
  let E := ∫ x, ‖g x‖^2 ∂μ
  let F := ∫ x in A, ‖z x‖ ∂μ
  let m := (μ A).toReal
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hF : 0 ≤ F := integral_nonneg (fun _ => norm_nonneg _)
  have hg : ∀ᵐ x ∂μ, x ∉ A → g x = 0 := by
    filter_upwards [he] with x hx hnot
    change v44Projection (v44L2Columns μ φ hφ) z x = 0
    rw [hx]
    exact Finset.sum_eq_zero (fun i _ => by rw [hs i x hnot, smul_zero])
  have hgi : Integrable (fun x => ‖g x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).1).mp (Lp.memLp g)
  have hzi : Integrable (fun x => ‖z x‖) μ :=
    ((Lp.memLp z).integrable (by norm_num)).norm
  have hzg : Integrable (fun x => inner ℂ (z x) (g x)) μ := by
    first | exact L2.integrable_inner z g | exact L2.integrable_inner ℂ z g | exact?
  have hgg : Integrable (fun x => inner ℂ (g x) (g x)) μ := by
    first | exact L2.integrable_inner g g | exact L2.integrable_inner ℂ g g | exact?
  have hm : E = ∫ x, (inner ℂ (z x) (g x)).re ∂μ := by
    calc
      E = ∫ x, (inner ℂ (g x) (g x)).re ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by simp [inner_self_eq_norm_sq_to_K])
      _ = (∫ x, inner ℂ (g x) (g x) ∂μ).re := integral_re hgg
      _ = (∫ x, inner ℂ (z x) (g x) ∂μ).re :=
        congrArg Complex.re (v44_L2_energy μ φ hφ z)
      _ = _ := (integral_re hzg).symm
  have hlo : (b c)^2/D^2*m ≤ E := by
    have hh := integral_mono_ae ((integrable_const ((b c)^2/D^2)).indicator hA) hgi (by
      filter_upwards [he,hbounds c] with x hx hy
      by_cases h : x ∈ A
      · rw [Set.indicator_of_mem h]
        change _ ≤ ‖v44Projection (v44L2Columns μ φ hφ) z x‖^2
        rw [hx]
        exact (hy h).1
      · rw [Set.indicator_of_notMem h]; positivity)
    rw [integral_indicator hA, integral_const] at hh
    simpa [E,m,Measure.real,smul_eq_mul,mul_comm] using hh
  have hup : E ≤ U*b c*F := by
    rw [hm]
    have hh := integral_mono_ae hzg.re ((hzi.const_mul (U*b c)).indicator hA) (by
      filter_upwards [he,hg,hbounds c] with x hx hzero hy
      by_cases h : x ∈ A
      · rw [Set.indicator_of_mem h]
        calc
          (inner ℂ (z x) (g x)).re ≤ ‖inner ℂ (z x) (g x)‖ := Complex.re_le_norm _
          _ ≤ ‖z x‖*‖g x‖ := norm_inner_le_norm _ _
          _ ≤ ‖z x‖*(U*b c) := mul_le_mul_of_nonneg_left
            (by change ‖v44Projection (v44L2Columns μ φ hφ) z x‖ ≤ _; rw [hx]; exact (hy h).2)
            (norm_nonneg _)
          _ = U*b c*‖z x‖ := by ring
      · rw [Set.indicator_of_notMem h, hzero h, inner_zero_right]; simp)
    rw [integral_indicator hA, integral_const_mul] at hh
    exact hh
  have hcoef : b c ≤ D^2*U*(F/m) := by
    have h1 : (b c)^2/D^2 ≤ E/m := (le_div_iff₀ hmass).2 hlo
    have h2 : E/m ≤ U*b c*(F/m) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hup hmass.le
    rcases v38_refit_coefficient (b c) D U (F/m) (E/m) (hb c) hD h1 h2 with h | h
    · exact h
    · rw [h]; positivity
  have hU2 : U^2 = D^3 := by dsimp [U]; rw [mul_pow, Real.sq_sqrt hD.le]; ring
  filter_upwards [he,hbounds c] with x hx hy hmem
  change ‖v44Projection (v44L2Columns μ φ hφ) z x‖ ≤ D^5*(F/m)
  rw [hx]
  calc
    _ ≤ U*b c := (hy hmem).2
    _ ≤ U*(D^2*U*(F/m)) := mul_le_mul_of_nonneg_left hcoef hU
    _ = D^5*(F/m) := by calc
      _ = D^2*U^2*(F/m) := by ring
      _ = _ := by rw [hU2]; ring

end V109Local

section V109Cut
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω H Q R I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype Q] [Fintype R] [Fintype I] [DecidableEq I]

/-- Include exactly the labels used on segment cells containing a given cut
atom, as prescribed on p.10. There is no bound on the global label count. -/
def v109CutMask (A : Q → Set Ω) (u : R → Set Ω) (mask : R → Finset I)
    (q : Q) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ r, A q ⊆ u r ∧ i ∈ mask r)

def v109MaskedColumn (A : Q → Set Ω) (u : R → Set Ω) (mask : R → Finset I)
    (φ : I → Ω → H) (q : Q) (i : I) : Ω → H := by
  classical
  exact if i ∈ v109CutMask A u mask q then (A q).indicator (φ i) else 0

theorem v109_masked_memLp (μ : Measure Ω) (A : Q → Set Ω)
    (u : R → Set Ω) (mask : R → Finset I) (φ : I → Ω → H)
    (hA : ∀ q, MeasurableSet (A q)) (hφ : ∀ i, MemLp (φ i) 2 μ) :
    ∀ q i, MemLp (v109MaskedColumn A u mask φ q i) 2 μ := by
  classical
  intro q i
  unfold v109MaskedColumn
  split_ifs
  · exact (hφ i).indicator (hA q)
  · exact MemLp.zero

theorem v109_masked_support (A : Q → Set Ω) (u : R → Set Ω)
    (mask : R → Finset I) (φ : I → Ω → H) :
    ∀ q i x, x ∉ A q → v109MaskedColumn A u mask φ q i x = 0 := by
  classical
  intro q i x hx
  by_cases h : i ∈ v109CutMask A u mask q <;>
    simp [v109MaskedColumn,h,Set.indicator_of_notMem hx]

/-- The actual segment representative, with the mask determined by all
segment ancestors of each cut. -/
def v109Representative (μ : Measure Ω) (A : Q → Set Ω)
    (u : R → Set Ω) (mask : R → Finset I) (φ : I → Ω → H)
    (hA : ∀ q, MeasurableSet (A q)) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (z : Lp H 2 μ) : Lp H 2 μ :=
  v45CutRepresentative μ (v109MaskedColumn A u mask φ)
    (v109_masked_memLp μ A u mask φ hA hφ) z

/-- Every original segment cell is tiled by its contained cut atoms. Its
selected column splits into those masked columns with coefficients 0 or 1.
The condition that cuts cannot straddle segment cells is explicit. -/
theorem v109_row_column_split (A : Q → Set Ω) (K : Set Ω)
    (u : R → Set Ω) (mask : R → Finset I) (φ : I → Ω → H)
    (hpart : ∀ x ∈ K, ∃! q, x ∈ A q) (hsub : ∀ q, A q ⊆ K)
    (hu : ∀ r, u r ⊆ K) (halign : ∀ q r, A q ⊆ u r ∨ Disjoint (A q) (u r))
    (r : R) (i : I) (hi : i ∈ mask r) (x : Ω) :
    (∑ p : Q × I, (if A p.1 ⊆ u r ∧ p.2 = i then (1:ℂ) else 0) •
      v109MaskedColumn A u mask φ p.1 p.2 x) = (u r).indicator (φ i) x := by
  classical
  by_cases hx : x ∈ K
  · obtain ⟨q,hq,huniq⟩ := hpart x hx
    rw [Finset.sum_eq_single (q,i)]
    · rcases halign q r with h | h
      · have hm : i ∈ v109CutMask A u mask q := by
          simp only [v109CutMask,Finset.mem_filter,Finset.mem_univ,true_and]
          exact ⟨r,h,hi⟩
        simp [h,hm,v109MaskedColumn,Set.indicator_of_mem hq,Set.indicator_of_mem (h hq)]
      · have hn : x ∉ u r := fun hmem => Set.disjoint_left.mp h hq hmem
        have hns : ¬ A q ⊆ u r := fun hsub' => hn (hsub' hq)
        simp [hns,Set.indicator_of_notMem hn]
    · intro p _ hp
      by_cases he : p.2 = i
      · have hne : p.1 ≠ q := fun he' => hp (Prod.ext he' he)
        have hnot : x ∉ A p.1 := fun hmem => hne (huniq _ hmem)
        rw [v109_masked_support A u mask φ p.1 p.2 x hnot, smul_zero]
      · simp [he]
    · simp
  · rw [Set.indicator_of_notMem (fun h => hx (hu r h))]
    apply Finset.sum_eq_zero
    intro p _
    rw [v109_masked_support A u mask φ p.1 p.2 x (fun h => hx (hsub _ h)),smul_zero]

/-- Coarse first-layer projection agrees for z and the constructed g_K.
Inactive coarse labels are zero columns. -/
theorem v109_segment_refit (μ : Measure Ω) (A : Q → Set Ω) (K : Set Ω)
    (u : R → Set Ω) (mask : R → Finset I) (φ : I → Ω → H)
    (hA : ∀ q, MeasurableSet (A q)) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (hd : ∀ q s, q ≠ s → Disjoint (A q) (A s))
    (hpart : ∀ x ∈ K, ∃! q, x ∈ A q) (hsub : ∀ q, A q ⊆ K)
    (hu : ∀ r, u r ⊆ K) (humeas : ∀ r, MeasurableSet (u r))
    (halign : ∀ q r, A q ⊆ u r ∨ Disjoint (A q) (u r))
    (r : R) (z : Lp H 2 μ) :
    let ψ : I → Ω → H := fun i => if i ∈ mask r then (u r).indicator (φ i) else 0
    let hψ : ∀ i, MemLp (ψ i) 2 μ := fun i => by
      classical
      dsimp [ψ]; split_ifs
      · exact (hφ i).indicator (humeas r)
      · exact MemLp.zero
    v44Projection (v44L2Columns μ ψ hψ) (v109Representative μ A u mask φ hA hφ z) =
      v44Projection (v44L2Columns μ ψ hψ) z := by
  classical
  dsimp only
  let χ := v109MaskedColumn A u mask φ
  let hχ := v109_masked_memLp μ A u mask φ hA hφ
  let Φ := v44L2Columns μ (fun p : Q × I => χ p.1 p.2) (fun p => hχ p.1 p.2)
  have hrep : v109Representative μ A u mask φ hA hφ z = v44Projection Φ z :=
    (v54_global_projection_eq_local_sum μ A χ hχ hd (v109_masked_support A u mask φ) z).symm
  rw [hrep]
  apply v44_nested_refit
  apply v44_l2_span_refinement
  intro i
  by_cases hi : i ∈ mask r
  · refine ⟨fun p => if A p.1 ⊆ u r ∧ p.2 = i then 1 else 0, Filter.Eventually.of_forall ?_⟩
    intro x
    simpa [hi,χ] using v109_row_column_split A K u mask φ hpart hsub hu halign r i hi x
  · refine ⟨fun _ => 0, Filter.Eventually.of_forall ?_⟩
    intro x
    simp [hi]

/-- Support, exact energy identity, and essential bound for the actual
representative; the local cap is derived, not assumed. The quantitative
synthesis estimates are the Lemma 3.2 input on the active mask, and the
cut-average premise is the size-stopping geometry. -/
theorem v109_segment_bounds (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Q → Set Ω) (K : Set Ω) (u : R → Set Ω) (mask : R → Finset I)
    (φ : I → Ω → H) (hA : ∀ q, MeasurableSet (A q)) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (hd : ∀ q s, q ≠ s → Disjoint (A q) (A s)) (hsub : ∀ q, A q ⊆ K)
    (hmass : ∀ q, 0 < (μ (A q)).toReal) (z : Lp H 2 μ)
    (D a : ℝ) (hD : 0 < D) (ha : 0 ≤ a)
    (havg : ∀ q, v109Average μ (A q) z ≤ 4*a)
    (b : Q → (I → ℂ) → ℝ) (hb : ∀ q c, 0 ≤ b q c)
    (hbound : ∀ q c, ∀ᵐ x ∂μ, x ∈ A q →
      (b q c)^2/D^2 ≤ ‖∑ i, c i • v109MaskedColumn A u mask φ q i x‖^2 ∧
      ‖∑ i, c i • v109MaskedColumn A u mask φ q i x‖ ≤ D*Real.sqrt D*b q c) :
    let g := v109Representative μ A u mask φ hA hφ z
    (∀ᵐ x ∂μ, x ∉ K → g x = 0) ∧
    (inner ℂ g g = inner ℂ z g) ∧ (∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a) := by
  dsimp only
  let χ := v109MaskedColumn A u mask φ
  let hχ := v109_masked_memLp μ A u mask φ hA hφ
  have hs := v109_masked_support A u mask φ
  refine ⟨v105_cut_rep_support μ A K χ hχ hd hs z hsub,
    v45_cut_energy μ A χ hχ hd hs z, ?_⟩
  apply v105_cut_rep_paper_bound μ A χ hχ hd hs z D a hD.le ha
    (fun q => v109Average μ (A q) z) havg
  intro q
  exact v109_ambient_refit_bound μ (A q) (hA q) (hmass q) (χ q) (hχ q)
    (hs q) z D hD (b q) (hb q) (hbound q)

end V109Cut
end OpenAI086

noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- A.e. bridge from actual Hilbert-space representatives to V104's
pointwise stopping-energy theorem. Null-set changes are made only to
norms and pairings, not to the L² elements or their energy. -/
theorem v109_L2_stopping_energy {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) (N : ℕ) (a : Ω → ℕ → ℝ) (M : Ω → ℝ)
    (z : Lp H 2 μ) (g : Fin (N+1) → Lp H 2 μ) (D : ℝ) (hD : 2 ≤ D)
    (hM : ∀ x, 0 ≤ M x) (ha : ∀ x n, 0 ≤ a x n)
    (hmaxa : ∀ x j, j ≤ N → a x j ≤ M x)
    (hcap : ∀ j, ∀ᵐ x ∂μ, ‖g j x‖ ≤ 4*D^5*a x j.val)
    (hzero : ∀ j, ∀ᵐ x ∂μ, ¬ v47SizeStop (a x) j.val → g j x = 0)
    (henergy : ∀ j, inner ℂ (g j) (g j) = inner ℂ z (g j))
    (hMi : Integrable (fun x => (M x)^2) μ)
    (hmax : (∫ x, (M x)^2 ∂μ) ≤ 4*‖z‖^2) :
    (∑ j, ‖g j‖^2) ≤ (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
  classical
  let good : Ω → Prop := fun x => ∀ j : Fin (N+1),
    ‖g j x‖ ≤ 4*D^5*a x j.val ∧ (¬ v47SizeStop (a x) j.val → g j x = 0)
  have hgood : ∀ᵐ x ∂μ, good x := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [hcap j,hzero j] with x hc hz
    exact ⟨hc,hz⟩
  let G : Fin (N+1) → Ω → ℝ := fun j x => if good x then ‖g j x‖ else 0
  let P : Fin (N+1) → Ω → ℝ := fun j x => if good x then (inner ℂ (z x) (g j x)).re else 0
  have hG (j : Fin (N+1)) : G j =ᵐ[μ] fun x => ‖g j x‖ := by
    filter_upwards [hgood] with x hx
    simp [G,hx]
  have hP (j : Fin (N+1)) : P j =ᵐ[μ] fun x => (inner ℂ (z x) (g j x)).re := by
    filter_upwards [hgood] with x hx
    simp [P,hx]
  have hG2 (j : Fin (N+1)) : (fun x => (G j x)^2) =ᵐ[μ] fun x => ‖g j x‖^2 :=
    (hG j).mono (fun _ hx => congrArg (fun r : ℝ => r^2) hx)
  have hgi (j : Fin (N+1)) : Integrable (fun x => ‖g j x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (g j)).1).mp (Lp.memLp (g j))
  have hzi : Integrable (fun x => ‖z x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp z).1).mp (Lp.memLp z)
  have hinner (j : Fin (N+1)) : Integrable (fun x => inner ℂ (z x) (g j x)) μ := by
    first | exact L2.integrable_inner z (g j) | exact L2.integrable_inner ℂ z (g j) | exact?
  have hmoment (j : Fin (N+1)) : (∫ x, P j x ∂μ) = ∫ x, (G j x)^2 ∂μ := by
    rw [integral_congr_ae (hP j),integral_congr_ae (hG2 j),← v98_L2_norm_sq_integral μ]
    calc
      _ = (∫ x, inner ℂ (z x) (g j x) ∂μ).re := integral_re (hinner j)
      _ = (inner ℂ z (g j)).re := by rw [L2.inner_def]
      _ = (inner ℂ (g j) (g j)).re := congrArg Complex.re (henergy j).symm
      _ = _ := by simp [inner_self_eq_norm_sq_to_K]
  have hGcap (x : Ω) (j : Fin (N+1)) : G j x ≤ 4*D^5*a x j.val := by
    by_cases hx : good x
    · simpa [G,hx] using (hx j).1
    · simp [G,hx]; exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith : 0 ≤ D) _)) (ha x _)
  have hGzero (x : Ω) (j : Fin (N+1)) (hn : ¬ v47SizeStop (a x) j.val) : G j x = 0 := by
    by_cases hx : good x
    · simp [G,hx,(hx j).2 hn]
    · simp [G,hx]
  have hpair (x : Ω) (j : Fin (N+1)) : P j x ≤ ‖z x‖*G j x := by
    by_cases hx : good x
    · simp only [P,G,hx,if_true]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    · simp [P,G,hx]
  have h := v104_representative_energy_from_depths μ N a (fun x => ‖z x‖) M G P D hD
    (fun _ => norm_nonneg _) hM ha hmaxa hGcap hGzero hpair hzi hMi
    (fun j => (hgi j).congr (hG2 j).symm) (fun j => (hinner j).re.congr (hP j).symm)
    hmoment (by rw [← v98_L2_norm_sq_integral μ z]; exact hmax)
  rw [← v98_L2_norm_sq_integral μ z] at h
  have he : (∑ j, ∫ x, (G j x)^2 ∂μ) = ∑ j, ‖g j‖^2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_congr_ae (hG2 j),← v98_L2_norm_sq_integral μ]
  rwa [he] at h

end OpenAI086

noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- Quantitative synthesis for a cut's active private columns, with the
original private coordinates retained in the common value space. Only
active labels are counted, even when the global label set is huge. -/
theorem v109_masked_private_bounds {Ω Q R : Type*} [MeasurableSpace Ω]
    [Fintype Q] [Fintype R] {n : ℕ}
    (A : Q → Set Ω) (u : R → Set Ω) (mask : R → Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ) (D : ℝ) (hD : 0 < D)
    (hε : ∀ i, 1/D ≤ ε i) (q : Q) (x : Ω) (hx : x ∈ A q)
    (hc : ((v109CutMask A u mask q).card:ℝ) ≤ D)
    (hcol : ∀ i ∈ v109CutMask A u mask q, ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (c : Fin n → ℂ) :
    let b := v42L2Norm (fun i => if i ∈ v109CutMask A u mask q then c i else 0)
    let w := ∑ i, c i • v109MaskedColumn A u mask (v44PrivateColumn φ ε) q i x
    b^2/D^2 ≤ ‖w‖^2 ∧ ‖w‖ ≤ D*Real.sqrt D*b := by
  classical
  dsimp only
  let B := v109CutMask A u mask q
  let d : Fin n → ℂ := fun i => if i ∈ B then c i else 0
  let W : Fin n → V44Value n := fun i =>
    v109MaskedColumn A u mask (v44PrivateColumn φ ε) q i x
  have he : (∑ i, c i • W i) = ∑ i, d i • v44PrivateColumn φ ε i x := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ B
    · have hi' : i ∈ v109CutMask A u mask q := hi
      simp [W,d,hi,hi',v109MaskedColumn,Set.indicator_of_mem hx]
    · have hi' : i ∉ v109CutMask A u mask q := hi
      simp [W,d,hi,hi',v109MaskedColumn]
  have he' : (∑ i, c i • W i) = ∑ i, d i • W i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ B
    · simp [d,hi]
    · have hw : W i = 0 := by
        have hh : i ∉ v109CutMask A u mask q := hi
        simp [W,v109MaskedColumn,hh]
      simp [d,hi,hw]
  have hn : ‖∑ i, d i • v44PrivateColumn φ ε i x‖ =
      v42L2Norm (v42Synthesis (φ x) ε d) := by
    simpa only [EuclideanSpace.norm_eq,v44_private_synthesis_coords,v42L2Norm]
  have hl := private_energy_lower_bound ε (fun i => ‖d i‖) D hD hε
  have hlow : (v42L2Norm d)^2/D^2 ≤ ‖∑ i, c i • W i‖^2 := by
    rw [he,hn,v42_synthesis_energy,v42_l2_sq]
    simp only [mul_pow] at hl
    have hEq : (∑ i, (‖d i‖/D)^2) = (∑ i, ‖d i‖^2)/D^2 := by
      simp only [div_pow,Finset.sum_div]
    rw [hEq] at hl
    linarith [sq_nonneg ‖∑ i, d i * φ x i‖]
  have hbudget : (∑ i, ‖W i‖^2) ≤ D^3 := by
    apply v98_column_pointwise B W D hD.le hc
    · intro i hi
      have hi' : i ∈ v109CutMask A u mask q := hi
      simpa [W,v109MaskedColumn,hi',Set.indicator_of_mem hx] using hcol i hi
    · intro i hi
      have hi' : i ∉ v109CutMask A u mask q := hi
      simp [W,v109MaskedColumn,hi']
  have hupper : ‖∑ i, c i • W i‖ ≤ D*Real.sqrt D*v42L2Norm d := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hD.le (Real.sqrt_nonneg D)) (v42_l2_nonneg d))).mp
    rw [he']
    calc
      _ ≤ (∑ i, ‖d i‖^2)*(∑ i, ‖W i‖^2) := v37_complex_vector_cs d W
      _ ≤ (∑ i, ‖d i‖^2)*D^3 :=
        mul_le_mul_of_nonneg_left hbudget (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ = (D*Real.sqrt D*v42L2Norm d)^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt hD.le,v42_l2_sq]; ring
  exact ⟨hlow,hupper⟩

/-- Specialize the segment construction to the manuscript's common private
coordinate value space. The abstract synthesis hypotheses in the preceding
bound are discharged by the actual active mask, private amplitude and
column norm assumptions; the global number of labels is unrestricted. -/
theorem v109_private_segment_bounds {Ω Q R : Type*} [MeasurableSpace Ω]
    [Fintype Q] [Fintype R] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Q → Set Ω) (K : Set Ω)
    (u : R → Set Ω) (mask : R → Finset (Fin n)) (φ : Ω → Fin n → ℂ)
    (ε : Fin n → ℝ) (hA : ∀ q, MeasurableSet (A q))
    (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (hd : ∀ q s, q ≠ s → Disjoint (A q) (A s)) (hsub : ∀ q, A q ⊆ K)
    (hmass : ∀ q, 0 < (μ (A q)).toReal) (z : Lp (V44Value n) 2 μ)
    (D a : ℝ) (hD : 0 < D) (ha : 0 ≤ a) (hε : ∀ i, 1/D ≤ ε i)
    (havg : ∀ q, v109Average μ (A q) z ≤ 4*a)
    (hcard : ∀ q, ((v109CutMask A u mask q).card:ℝ) ≤ D)
    (hcol : ∀ q, ∀ᵐ x ∂μ, x ∈ A q →
      ∀ i ∈ v109CutMask A u mask q, ‖v44PrivateColumn φ ε i x‖ ≤ D) :
    let g := v109Representative μ A u mask (v44PrivateColumn φ ε) hA hφ z
    (∀ᵐ x ∂μ, x ∉ K → g x = 0) ∧
    (inner ℂ g g = inner ℂ z g) ∧ (∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a) := by
  classical
  apply v109_segment_bounds μ A K u mask (v44PrivateColumn φ ε) hA hφ hd hsub
    hmass z D a hD ha havg
    (fun q c => v42L2Norm (fun i => if i ∈ v109CutMask A u mask q then c i else 0))
    (fun _ _ => v42_l2_nonneg _) 
  intro q c
  filter_upwards [hcol q] with x hx hmem
  exact v109_masked_private_bounds A u mask φ ε D hD hε q x hmem (hcard q) (hx hmem) c

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- The active mask count is a consequence of the pathwise birth budget:
every active label was born on an ancestor of the cut atom. -/
theorem v109_cut_mask_card {Ω Q R I : Type*} [Fintype I] [Fintype Q] [Fintype R]
    [DecidableEq I] (A : Q → Set Ω) (u : R → Set Ω) (mask : R → Finset I)
    (birth : I → Set Ω) (q : Q) (x : Ω) (hx : x ∈ A q) (D : ℝ)
    (hbirth : ∀ r i, i ∈ mask r → u r ⊆ birth i)
    [DecidablePred (fun i => x ∈ birth i)]
    (hpath : ((Finset.univ.filter (fun i => x ∈ birth i)).card:ℝ) ≤ D) :
    ((v109CutMask A u mask q).card:ℝ) ≤ D := by
  classical
  have hs : v109CutMask A u mask q ⊆ Finset.univ.filter (fun i => x ∈ birth i) := by
    intro i hi
    simp only [v109CutMask,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    obtain ⟨r,hr,hm⟩ := hi
    exact hbirth r i hm (hr hx)
  exact (show ((v109CutMask A u mask q).card:ℝ) ≤ _ by
    exact_mod_cast Finset.card_le_card hs).trans hpath

/-- Finite-valued functions on an actual measurable partition are
integrable for a finite measure. No point-sampling assumption. -/
theorem v109_cell_constant_integrable {Ω Q : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] (μ : Measure Ω) [IsFiniteMeasure μ]
    (cell : Ω → Q) (hm : ∀ q, MeasurableSet {x | cell x = q}) (b : Q → ℝ) :
    Integrable (fun x => b (cell x)) μ := by
  classical
  have he : (fun x => b (cell x)) = fun x => ∑ q,
      ({y | cell y = q} : Set Ω).indicator (fun _ => b q) x := by
    funext x
    rw [Finset.sum_eq_single (cell x)]
    · simp
    · intro q _ hq
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hq) _
    · simp
  rw [he]
  exact integrable_finset_sum _ (fun q _ => (integrable_const (b q)).indicator (hm q))

/-- The logarithmic bound with the maximal theorem discharged for the
actual measured finite tree. The remaining depth-representative support,
cap and energy identities must be supplied by the spatial root assembly. -/
theorem v109_measured_stopping_energy {Ω H Q C : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (cell : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | cell x = q}) (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp H 2 μ) (g : Fin (N+1) → Lp H 2 μ) (D : ℝ) (hD : 2 ≤ D) :
    let a : Ω → ℕ → ℝ := fun x j => v37CellAverage ancestor
      (fun q => (μ {y | cell y = q}).toReal) (v47LeafMean μ cell (fun y => ‖z y‖)) j
      (ancestor j (cell x))
    (∀ j, ∀ᵐ x ∂μ, ‖g j x‖ ≤ 4*D^5*a x j.val) →
    (∀ j, ∀ᵐ x ∂μ, ¬ v47SizeStop (a x) j.val → g j x = 0) →
    (∀ j, inner ℂ (g j) (g j) = inner ℂ z (g j)) →
    (∑ j, ‖g j‖^2) ≤ (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
  dsimp only
  intro hcap hzero he
  let f : Ω → ℝ := fun x => ‖z x‖
  let w : Q → ℝ := fun q => (μ {y | cell y = q}).toReal
  let b := v47LeafMean μ cell f
  let a : ℕ → Q → ℝ := fun j q => v37CellAverage ancestor w b j (ancestor j q)
  let M : Ω → ℝ := fun x => v37RunningMax a (N+1) (cell x)
  have hf : Integrable f μ := ((Lp.memLp z).integrable (by norm_num)).norm
  have hs : Integrable (fun x => (f x)^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp z).1).mp (Lp.memLp z)
  have hb (q : Q) : 0 ≤ b q := div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) ENNReal.toReal_nonneg
  have ha (j : ℕ) (q : Q) : 0 ≤ a j q := by
    dsimp [a,v37CellAverage]
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro i _
      split_ifs <;> first | exact mul_nonneg ENNReal.toReal_nonneg (hb i) | exact le_rfl
    · apply Finset.sum_nonneg
      intro i _
      split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  apply v109_L2_stopping_energy μ N (fun x j => a j (cell x)) M z g D hD
    (fun x => v37_max_nonneg a (N+1) (cell x)) (fun x j => ha j (cell x))
    (fun x j hj => v47_running_max_ge a (N+1) j (by omega) (cell x)) hcap hzero he
  · exact v109_cell_constant_integrable μ cell hm (fun q => (v37RunningMax a (N+1) q)^2)
  · rw [v98_L2_norm_sq_integral μ z]
    exact v47_measured_maximal_L2 μ cell hm ancestor href f hf hs (N+1)

end OpenAI086

/-! V109.1: stopping-cut geometry and disjoint root assembly. These are
source candidates; the dependent family of all spatial cut refits still
has to be instantiated from the concrete dyadic tree. -/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- The decision to start a new size segment is constant on the current
cell, since only averages at this and coarser depths are used. -/
theorem v1091_stop_prefix_congr (a b : ℕ → ℝ) (n : ℕ)
    (h : ∀ j ≤ n, a j = b j) : v47SizeStop a n ↔ v47SizeStop b n := by
  cases n with
  | zero => simp [v47SizeStop]
  | succ n =>
    have hr := (v46_path_prefix_congr a b n (fun j hj => h j (by omega))).1
    have ha := h (v46RootDepth a n) (by have := v46_root_depth_le a n; omega)
    simp only [v47SizeStop, h (n+1) (le_refl _), ha, hr]

/-- Being a selected root at depth n is equivalent to the last-root
index being n, including the initial root at depth zero. -/
theorem v1091_stop_iff_root (a : ℕ → ℝ) (n : ℕ) :
    v47SizeStop a n ↔ v46RootDepth a n = n := by
  cases n with
  | zero => simp [v47SizeStop,v46RootDepth]
  | succ n =>
    have h := v46_root_depth_le a n
    by_cases hs : 2*a (v46RootDepth a n) < a (n+1)
    · simp [v47SizeStop,v46RootDepth,hs]
    · simp [v47SizeStop,v46RootDepth,hs,show v46RootDepth a n ≠ n+1 by omega]

/-- No stop in the following k levels means the root stays fixed. -/
theorem v1091_root_persists (a : ℕ → ℝ) (j k : ℕ)
    (h : ∀ i < k, ¬ v47SizeStop a (j+1+i)) :
    v46RootDepth a (j+k) = v46RootDepth a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := ih (fun i hi => h i (by omega))
    have hn := h k (by omega)
    have he : j+1+k = (j+k)+1 := by omega
    rw [he, v47SizeStop] at hn
    rw [show j+(k+1) = (j+k)+1 by omega, v46RootDepth, if_neg hn, hp]

/-- The next cut after a selected root is the first proper stopping
cell, or the extra terminal generation. The offset starts at j+1. -/
def v1091NextCut {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω) : ℕ :=
  v21FirstStop (fun i y => cell (j+1+i) y)
    (fun i c => ∃ y, cell (j+1+i) y = c ∧
      v47SizeStop (fun n => avg n (cell n y)) (j+1+i)) T x

/-- The actual cut is a whole cell, even if different paths stop at
unequal depths. Its label includes depth, not only the cell name. -/
theorem v1091_next_cut_fiber {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y)
    (x y : Ω) :
    (v1091NextCut cell avg j T y, cell (j+1+v1091NextCut cell avg j T y) y) =
      (v1091NextCut cell avg j T x, cell (j+1+v1091NextCut cell avg j T x) x) ↔
      cell (j+1+v1091NextCut cell avg j T x) y =
        cell (j+1+v1091NextCut cell avg j T x) x := by
  exact v21_cut_fiber_eq_cell (fun i y => cell (j+1+i) y)
    (fun i c => ∃ y, cell (j+1+i) y = c ∧
      v47SizeStop (fun n => avg n (cell n y)) (j+1+i)) T
    (fun a b hab x y hxy => href _ _ (by omega) x y hxy) x y

/-- The cut depth is bounded by the added final generation. -/
theorem v1091_next_cut_le {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω) :
    v1091NextCut cell avg j T x ≤ T :=
  v21_first_stop_horizon _ _ _ _

/-- Before the cut, no subsequent size stop has occurred. -/
theorem v1091_no_stop_before_cut {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω) (i : ℕ)
    (hi : i < v1091NextCut cell avg j T x) :
    ¬ v47SizeStop (fun n => avg n (cell n x)) (j+1+i) := by
  intro hs
  exact (v21_no_earlier_stop (fun i y => cell (j+1+i) y)
    (fun i c => ∃ y, cell (j+1+i) y = c ∧
      v47SizeStop (fun n => avg n (cell n y)) (j+1+i)) T x i hi) ⟨x,rfl,hs⟩

/-- Cut-average bound from the *constructed* next-stop rule, not from
an independently supplied bound for each cut. Only the dyadic child
average inequality remains as a geometric input. -/
theorem v1091_next_cut_average {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω)
    (hn : ∀ n, 0 ≤ avg n (cell n x))
    (hchild : ∀ n, avg (n+1) (cell (n+1) x) ≤ 2*avg n (cell n x))
    (hs : v47SizeStop (fun n => avg n (cell n x)) j) :
    avg (j+1+v1091NextCut cell avg j T x) (cell (j+1+v1091NextCut cell avg j T x) x)
      ≤ 4*avg j (cell j x) := by
  let a : ℕ → ℝ := fun n => avg n (cell n x)
  let k := v1091NextCut cell avg j T x
  have hr := v1091_root_persists a j k (fun i hi => v1091_no_stop_before_cut cell avg j T x i hi)
  rw [(v1091_stop_iff_root a j).mp hs] at hr
  have h := v46_cut_average a hn (j+k) (hchild (j+k))
  rw [hr] at h
  change a (j+1+k) ≤ 4*a j
  rw [show j+1+k = j+k+1 by omega]
  exact h

/-- At equal measure children, the normalized weighted mean can grow by
at most two. This uses positive child mass and nonnegative terminal
integrals, rather than a point sample. -/
theorem v1091_weighted_child_average {Q C : Type*} [Fintype Q] [DecidableEq C]
    (ancestor : ℕ → Q → C) (w b : Q → ℝ) (n : ℕ) (q : Q)
    (hw : ∀ r, 0 ≤ w r) (hb : ∀ r, 0 ≤ b r)
    (href : ∀ r, ancestor (n+1) r = ancestor (n+1) q → ancestor n r = ancestor n q)
    (hpos : 0 < ∑ r, if ancestor (n+1) r = ancestor (n+1) q then w r else 0)
    (hhalf : (∑ r, if ancestor n r = ancestor n q then w r else 0) =
      2*(∑ r, if ancestor (n+1) r = ancestor (n+1) q then w r else 0)) :
    v37CellAverage ancestor w b (n+1) (ancestor (n+1) q) ≤
      2*v37CellAverage ancestor w b n (ancestor n q) := by
  classical
  have hnum : (∑ r, if ancestor (n+1) r = ancestor (n+1) q then w r*b r else 0) ≤
      ∑ r, if ancestor n r = ancestor n q then w r*b r else 0 := by
    apply Finset.sum_le_sum
    intro r _
    by_cases h : ancestor (n+1) r = ancestor (n+1) q
    · simp [h,href r h]
    · by_cases hp : ancestor n r = ancestor n q
      · simpa [h,hp] using mul_nonneg (hw r) (hb r)
      · simp [h,hp]
  unfold v37CellAverage
  rw [hhalf]
  calc
    _ ≤ _ / (∑ r, if ancestor (n+1) r = ancestor (n+1) q then w r else 0) :=
      div_le_div_of_nonneg_right hnum hpos.le
    _ = _ := by field_simp [hpos.ne'] <;> ring

section RootAssembly
variable {Ω H C : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype C] [DecidableEq C]

/-- Patch arbitrary L² pieces on one disjoint measurable level. The
pointwise identity and energy identity are both derived in the ambient
Hilbert space. No bound on the number of cells is used. -/
theorem v1091_level_patch (μ : Measure Ω) (cell : Ω → C)
    (g : C → Lp H 2 μ) (hs : ∀ c, ∀ᵐ x ∂μ, cell x ≠ c → g c x = 0) :
    ∀ᵐ x ∂μ, (∑ c, g c) x = g (cell x) x := by
  classical
  have hall : ∀ᵐ x ∂μ, ∀ c, cell x ≠ c → g c x = 0 := ae_all_iff.mpr hs
  filter_upwards [v105_lp_sum_ae μ g,hall] with x hx hz
  rw [hx, Finset.sum_eq_single (cell x)]
  · intro c _ hc
    exact hz c (Ne.symm hc)
  · simp

theorem v1091_level_inner (μ : Measure Ω) (cell : Ω → C)
    (z : Lp H 2 μ) (g : C → Lp H 2 μ)
    (hs : ∀ c, ∀ᵐ x ∂μ, cell x ≠ c → g c x = 0)
    (he : ∀ c, inner ℂ (g c) (g c) = inner ℂ z (g c)) :
    inner ℂ (∑ c, g c) (∑ c, g c) = inner ℂ z (∑ c, g c) := by
  classical
  rw [inner_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [sum_inner, Finset.sum_eq_single c]
  · exact he c
  · intro d _ hd
    apply v45_disjoint_L2_inner μ {x | cell x = d} {x | cell x = c}
    · rw [Set.disjoint_left]
      intro x hx hy
      exact hd (hx.symm.trans hy)
    · exact hs d
    · exact hs c
  · simp

/-- At a fixed depth the disjoint-root squared energies sum exactly,
not merely up to a cardinality-dependent Cauchy--Schwarz bound. -/
theorem v1091_level_norm_sq (μ : Measure Ω) (cell : Ω → C)
    (g : C → Lp H 2 μ) (hs : ∀ c, ∀ᵐ x ∂μ, cell x ≠ c → g c x = 0) :
    ‖∑ c, g c‖^2 = ∑ c, ‖g c‖^2 := by
  classical
  have h : inner ℂ (∑ c, g c) (∑ c, g c) = ∑ c, inner ℂ (g c) (g c) := by
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [sum_inner, Finset.sum_eq_single c]
    · intro d _ hd
      apply v45_disjoint_L2_inner μ {x | cell x = d} {x | cell x = c}
      · rw [Set.disjoint_left]
        intro x hx hy
        exact hd (hx.symm.trans hy)
      · exact hs d
      · exact hs c
    · simp
  have hr := congrArg Complex.re h
  simpa [inner_self_eq_norm_sq_to_K] using hr

/-- Non-stopping cells contribute the actual zero L² element. Selection
uses the recursive size rule on the measured paths. -/
def v1091SelectedPiece (μ : Measure Ω) (cell : ℕ → Ω → C)
    (a : ℕ → C → ℝ) (j : ℕ) (g : C → Lp H 2 μ) (c : C) : Lp H 2 μ := by
  classical
  exact if ∃ x, cell j x = c ∧ v47SizeStop (fun n => a n (cell n x)) j then g c else 0

/-- Root-to-depth assembly on the measured tree. Inputs are the *local*
representative support, energy and average cap (as in V109); the global
cap, stopping support and energy are derived. The final result is a sum
of the squared norms of the selected roots, not a depth surrogate. -/
theorem v1091_measured_root_energy {Q : Type*} [Fintype Q] [DecidableEq Q]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp H 2 μ) (g : Fin (N+1) → C → Lp H 2 μ) (D : ℝ) (hD : 2 ≤ D) :
    let cell : ℕ → Ω → C := fun n x => ancestor n (leaf x)
    let a : ℕ → C → ℝ := fun n c => v37CellAverage ancestor
      (fun q => (μ {x | leaf x = q}).toReal) (v47LeafMean μ leaf (fun x => ‖z x‖)) n c
    (∀ j c, ∀ᵐ x ∂μ, cell j.val x ≠ c → g j c x = 0) →
    (∀ j c, inner ℂ (g j c) (g j c) = inner ℂ z (g j c)) →
    (∀ j c, ∀ᵐ x ∂μ, cell j.val x = c → ‖g j c x‖ ≤ 4*D^5*a j.val c) →
    (∑ j, ∑ c, ‖v1091SelectedPiece μ cell a j.val (g j) c‖^2) ≤
      (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
  classical
  dsimp only
  intro hs he hc
  let cell : ℕ → Ω → C := fun n x => ancestor n (leaf x)
  let a : ℕ → C → ℝ := fun n c => v37CellAverage ancestor
      (fun q => (μ {x | leaf x = q}).toReal) (v47LeafMean μ leaf (fun x => ‖z x‖)) n c
  let p : Fin (N+1) → C → Lp H 2 μ := fun j => v1091SelectedPiece μ cell a j.val (g j)
  let G : Fin (N+1) → Lp H 2 μ := fun j => ∑ c, p j c
  have ha (n : ℕ) (c : C) : 0 ≤ a n c := by
    dsimp [a,v37CellAverage]
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro q _
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) ENNReal.toReal_nonneg)
      · exact le_rfl
    · apply Finset.sum_nonneg
      intro q _
      split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  have hp (j : Fin (N+1)) (c : C) : ∀ᵐ x ∂μ, cell j.val x ≠ c → p j c x = 0 := by
    dsimp [p,v1091SelectedPiece]
    split_ifs
    · exact hs j c
    · have hz : (fun x => (0 : Lp H 2 μ) x) =ᵐ[μ] (fun _ => (0:H)) := Lp.coeFn_zero
      filter_upwards [hz] with x hx _
      exact hx
  have hpe (j : Fin (N+1)) (c : C) : inner ℂ (p j c) (p j c) = inner ℂ z (p j c) := by
    dsimp [p,v1091SelectedPiece]
    split_ifs
    · exact he j c
    · simp
  have hpc (j : Fin (N+1)) (c : C) : ∀ᵐ x ∂μ,
      cell j.val x = c → ‖p j c x‖ ≤ 4*D^5*a j.val c := by
    dsimp [p,v1091SelectedPiece]
    split_ifs
    · exact hc j c
    · have hz : (fun x => (0 : Lp H 2 μ) x) =ᵐ[μ] (fun _ => (0:H)) := Lp.coeFn_zero
      filter_upwards [hz] with x hx _
      rw [hx,norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith : 0 ≤ D) _)) (ha _ _)
  have hGcap (j : Fin (N+1)) : ∀ᵐ x ∂μ, ‖G j x‖ ≤ 4*D^5*a j.val (cell j.val x) := by
    have hall := ae_all_iff.mpr (hpc j)
    filter_upwards [v1091_level_patch μ (cell j.val) (p j) (hp j),hall] with x hx hb
    change ‖(∑ c, p j c) x‖ ≤ _
    rw [hx]
    exact hb (cell j.val x) rfl
  have hGzero (j : Fin (N+1)) : ∀ᵐ x ∂μ,
      ¬ v47SizeStop (fun n => a n (cell n x)) j.val → G j x = 0 := by
    have hlocal (c : C) : ∀ᵐ x ∂μ, cell j.val x = c →
        ¬ v47SizeStop (fun n => a n (cell n x)) j.val → p j c x = 0 := by
      dsimp [p,v1091SelectedPiece]
      split_ifs with hsel
      · obtain ⟨y,hy,hstop⟩ := hsel
        filter_upwards [] with x hx hn
        exfalso
        apply hn
        apply (v1091_stop_prefix_congr (fun n => a n (cell n y)) (fun n => a n (cell n x)) j.val ?_).mp hstop
        intro n hn'
        rw [href n j.val hn' (leaf y) (leaf x) (hy.trans hx.symm)]
      · have hz : (fun x => (0 : Lp H 2 μ) x) =ᵐ[μ] (fun _ => (0:H)) := Lp.coeFn_zero
        filter_upwards [hz] with x hx _ _
        exact hx
    have hall := ae_all_iff.mpr hlocal
    filter_upwards [v1091_level_patch μ (cell j.val) (p j) (hp j),hall] with x hx hb hn
    change (∑ c, p j c) x = 0
    rw [hx]
    exact hb (cell j.val x) rfl hn
  have hbound := v109_measured_stopping_energy μ N leaf hm ancestor href z G D hD hGcap hGzero
    (fun j => v1091_level_inner μ (cell j.val) z (p j) (hp j) (hpe j))
  have hsum : (∑ j, ‖G j‖^2) = ∑ j, ∑ c, ‖p j c‖^2 := by
    apply Finset.sum_congr rfl
    intro j _
    exact v1091_level_norm_sq μ (cell j.val) (p j) (hp j)
  rw [hsum] at hbound
  exact hbound

end RootAssembly
end OpenAI086

namespace OpenAI086

/-- The last selected root never moves to an earlier depth. -/
theorem v1091_root_monotone (a : ℕ → ℝ) : Monotone (v46RootDepth a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [v46RootDepth]
  split_ifs
  · exact (v46_root_depth_le a n).trans (Nat.le_succ n)
  · exact le_rfl

/-- A nonterminal cut is a genuine stopping root, not an arbitrary cut
chosen independently of the recursive size rule. -/
theorem v1091_cut_is_stop {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y)
    (h : v1091NextCut cell avg j T x < T) :
    v47SizeStop (fun n => avg n (cell n x)) (j+1+v1091NextCut cell avg j T x) := by
  let k := v1091NextCut cell avg j T x
  have he := v21_first_stop_eligible (fun i y => cell (j+1+i) y)
    (fun i c => ∃ y, cell (j+1+i) y = c ∧
      v47SizeStop (fun n => avg n (cell n y)) (j+1+i)) T x
  change (k ≤ T ∧ ∃ y, cell (j+1+k) y = cell (j+1+k) x ∧
    v47SizeStop (fun n => avg n (cell n y)) (j+1+k)) ∨ k = T at he
  rcases he with ⟨_,y,hy,hs⟩ | he
  · apply (v1091_stop_prefix_congr (fun n => avg n (cell n y))
      (fun n => avg n (cell n x)) (j+1+k) ?_).mp hs
    intro n hn
    rw [href n _ hn y x hy]
  · exact (ne_of_lt h he).elim

/-- A cut atom is contained in its original root. -/
theorem v1091_cut_inside_root {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T : ℕ) (x : Ω)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y) :
    {y | cell (j+1+v1091NextCut cell avg j T x) y = cell (j+1+v1091NextCut cell avg j T x) x} ⊆
      {y | cell j y = cell j x} := by
  intro y hy
  exact href j _ (by omega) y x hy

/-- Every cut is either inside a retained row cell or disjoint from it.
The horizon j+1+T includes an extra final generation below the last
row depth j+T, as on p.10. No cut may straddle a retained row cell. -/
theorem v1091_cut_segment_alignment {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (j T n : ℕ) (x y : Ω)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y)
    (hn : n ≤ j+T) (howner : v46RootDepth (fun i => avg i (cell i y)) n = j) :
    let A : Set Ω := {z | cell (j+1+v1091NextCut cell avg j T x) z = cell (j+1+v1091NextCut cell avg j T x) x}
    let U : Set Ω := {z | cell n z = cell n y}
    A ⊆ U ∨ Disjoint A U := by
  dsimp only
  let k := v1091NextCut cell avg j T x
  let d := j+1+k
  by_cases h : ∃ z, cell d z = cell d x ∧ cell n z = cell n y
  · obtain ⟨z,hzx,hzy⟩ := h
    have hnd : n < d := by
      by_contra hle
      have hdn : d ≤ n := by omega
      have hk : k < T := by dsimp [d] at hdn; omega
      have hs := v1091_cut_is_stop cell avg j T x href hk
      have hsz : v47SizeStop (fun i => avg i (cell i z)) d := by
        apply (v1091_stop_prefix_congr (fun i => avg i (cell i x))
          (fun i => avg i (cell i z)) d ?_).mp hs
        intro i hi
        rw [href i d hi x z hzx.symm]
      have hrz := (v1091_stop_iff_root (fun i => avg i (cell i z)) d).mp hsz
      have hmon := v1091_root_monotone (fun i => avg i (cell i z)) hdn
      have hsame := (v46_path_prefix_congr (fun i => avg i (cell i z))
        (fun i => avg i (cell i y)) n (fun i hi => by rw [href i n hi z y hzy])).1
      rw [hrz,hsame,howner] at hmon
      dsimp [d] at hmon
      omega
    left
    intro w hw
    exact (href n d hnd.le w z (hw.trans hzx.symm)).trans hzy
  · right
    rw [Set.disjoint_left]
    intro z hz hz'
    exact h ⟨z,hz,hz'⟩

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- The weighted mass of an ancestor is exactly its measured mass. This
allows the dyadic half-length condition to be expressed on actual cells. -/
theorem v1091_ancestor_mass {Ω Q C : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [DecidableEq C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (parent : Q → C) (c : C)
    (hc : MeasurableSet {x | parent (leaf x) = c}) :
    (∑ q, if parent q = c then (μ {x | leaf x = q}).toReal else 0) =
      (μ {x | parent (leaf x) = c}).toReal := by
  have h := v47_coarse_integral μ leaf hm parent c (fun _ => (1:ℝ))
    (integrable_const 1) hc
  simpa [integral_const,Measure.real,smul_eq_mul] using h.symm

/-- Real measured child-average inequality. The geometry is now just the
positive mass and half-mass equality of the two actual cells. -/
theorem v1091_measured_child_average {Ω Q C : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [DecidableEq C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (ancestor : ℕ → Q → C)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) (q : Q)
    (href : ∀ r, ancestor (n+1) r = ancestor (n+1) q → ancestor n r = ancestor n q)
    (hc : ∀ k c, MeasurableSet {x | ancestor k (leaf x) = c})
    (hpos : 0 < (μ {x | ancestor (n+1) (leaf x) = ancestor (n+1) q}).toReal)
    (hhalf : (μ {x | ancestor n (leaf x) = ancestor n q}).toReal =
      2*(μ {x | ancestor (n+1) (leaf x) = ancestor (n+1) q}).toReal) :
    v37CellAverage ancestor (fun r => (μ {x | leaf x = r}).toReal)
      (v47LeafMean μ leaf f) (n+1) (ancestor (n+1) q) ≤
    2*v37CellAverage ancestor (fun r => (μ {x | leaf x = r}).toReal)
      (v47LeafMean μ leaf f) n (ancestor n q) := by
  apply v1091_weighted_child_average ancestor _ _ n q
    (fun _ => ENNReal.toReal_nonneg)
    (fun _ => div_nonneg (integral_nonneg hf) ENNReal.toReal_nonneg) href
  · rw [v1091_ancestor_mass μ leaf hm (ancestor (n+1)) _ (hc _ _)]
    exact hpos
  · rw [v1091_ancestor_mass μ leaf hm (ancestor n) _ (hc _ _),
      v1091_ancestor_mass μ leaf hm (ancestor (n+1)) _ (hc _ _)]
    exact hhalf

end OpenAI086

/-! V109.2: finite positive-mass spatial instantiation of the stopping
representatives. Actual cut and retained-cell index sets are constructed
from the first-stop rule. The final family is in the common ambient L²
space. The balanced measured tree is still an input; its construction
from the paper's arbitrary Lebesgue dyadic root is a separate obligation.
These declarations are source-level candidates, not kernel certificates. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

section V1092Cuts
variable {Ω C : Type*} [Fintype C]

/-- Nonempty cut cells inside the root, with depth part of the index. -/
def V1092CutIndex (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) :=
  {p : Fin (T+1) × C // ∃ x : Ω, cell j x = c ∧
    v1091NextCut cell avg j T x = p.1.val ∧ cell (j+1+p.1.val) x = p.2}

def v1092CutSet (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) (p : V1092CutIndex cell avg j T c) : Set Ω :=
  {x | cell (j+1+p.val.1.val) x = p.val.2}

/-- Nonempty retained cells in the actual size segment of this root. -/
def V1092RowIndex (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) :=
  {p : Fin (j+T+1) × C // ∃ x : Ω, cell j x = c ∧ cell p.1.val x = p.2 ∧
    v46RootDepth (fun k => avg k (cell k x)) p.1.val = j}

def v1092RowSet (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) (p : V1092RowIndex cell avg j T c) : Set Ω :=
  {x | cell p.val.1.val x = p.val.2}

noncomputable instance (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) : Fintype (V1092CutIndex cell avg j T c) := by
  classical
  unfold V1092CutIndex
  infer_instance

noncomputable instance (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C) : Fintype (V1092RowIndex cell avg j T c) := by
  classical
  unfold V1092RowIndex
  infer_instance

/-- Membership in a constructed cut fixes both its depth and its cell. -/
theorem v1092_cut_label (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y)
    (p : V1092CutIndex cell avg j T c) (x : Ω)
    (hx : x ∈ v1092CutSet cell avg j T c p) :
    v1091NextCut cell avg j T x = p.val.1.val ∧ cell j x = c := by
  obtain ⟨y,hy,hk,hcell⟩ := p.property
  have hx' : cell (j+1+p.val.1.val) x = cell (j+1+p.val.1.val) y := hx.trans hcell.symm
  have hl := (v1091_next_cut_fiber cell avg j T href y x).2 (by simpa only [hk] using hx')
  exact ⟨(congrArg Prod.fst hl).trans hk, (href j _ (by omega) x y hx').trans hy⟩

/-- The actual cuts partition the root, including the extra final depth. -/
theorem v1092_cut_partition (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y) :
    (∀ x ∈ {x | cell j x = c}, ∃! p : V1092CutIndex cell avg j T c,
      x ∈ v1092CutSet cell avg j T c p) ∧
    (∀ p, v1092CutSet cell avg j T c p ⊆ {x | cell j x = c}) ∧
    (∀ p s, p ≠ s → Disjoint (v1092CutSet cell avg j T c p) (v1092CutSet cell avg j T c s)) := by
  classical
  have hu (p s : V1092CutIndex cell avg j T c) (x : Ω)
      (hp : x ∈ v1092CutSet cell avg j T c p) (hs : x ∈ v1092CutSet cell avg j T c s) : p = s := by
    have hk := (v1092_cut_label cell avg j T c href p x hp).1.symm.trans
      (v1092_cut_label cell avg j T c href s x hs).1
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext hk
    · change p.val.2 = s.val.2
      change cell (j+1+p.val.1.val) x = p.val.2 at hp
      change cell (j+1+s.val.1.val) x = s.val.2 at hs
      rw [hk] at hp
      exact hp.symm.trans hs
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    let k := v1091NextCut cell avg j T x
    let p : V1092CutIndex cell avg j T c :=
      ⟨(⟨k, by have := v1091_next_cut_le cell avg j T x; dsimp [k]; omega⟩,
        cell (j+1+k) x), ⟨x,hx,rfl,rfl⟩⟩
    exact ⟨p,rfl,fun s hs => hu s p x hs rfl⟩
  · intro p x hx
    exact (v1092_cut_label cell avg j T c href p x hx).2
  · intro p s hne
    rw [Set.disjoint_left]
    intro x hp hs
    exact hne (hu p s x hp hs)

/-- Retained cells are contained in their root and are tiled by the
actual cut partition; no free alignment hypothesis remains. -/
theorem v1092_row_geometry (cell : ℕ → Ω → C) (avg : ℕ → C → ℝ)
    (j T : ℕ) (c : C)
    (href : ∀ a b, a ≤ b → ∀ x y, cell b x = cell b y → cell a x = cell a y) :
    (∀ r : V1092RowIndex cell avg j T c, v1092RowSet cell avg j T c r ⊆ {x | cell j x = c}) ∧
    (∀ (p : V1092CutIndex cell avg j T c) (r : V1092RowIndex cell avg j T c),
      v1092CutSet cell avg j T c p ⊆ v1092RowSet cell avg j T c r ∨
      Disjoint (v1092CutSet cell avg j T c p) (v1092RowSet cell avg j T c r)) := by
  constructor
  · intro r x hx
    obtain ⟨y,hy,hcell,ho⟩ := r.property
    have hj : j ≤ r.val.1.val := by
      rw [← ho]; exact v46_root_depth_le _ _
    exact (href j _ hj x y (hx.trans hcell.symm)).trans hy
  · intro p r
    obtain ⟨x,hx,hk,hxc⟩ := p.property
    obtain ⟨y,hy,hyc,ho⟩ := r.property
    have hn : r.val.1.val ≤ j+T := by have := r.val.1.isLt; omega
    have h := v1091_cut_segment_alignment cell avg j T r.val.1.val x y href hn ho
    simpa only [hk,hxc,hyc,v1092CutSet,v1092RowSet] using h

end V1092Cuts

section V1092Measured
variable {Ω Q C : Type*} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
    [Fintype C] [DecidableEq C]

/-- Every ancestor fiber is measurable by a finite union of terminal
fibers, independent of the values taken by the continuous input. -/
theorem v1092_cell_measurable (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (ancestor : ℕ → Q → C) (k : ℕ) (c : C) :
    MeasurableSet {x | ancestor k (leaf x) = c} := by
  classical
  have he : {x | ancestor k (leaf x) = c} =
      ⋃ q : Q, if ancestor k q = c then {x | leaf x = q} else ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hx; exact ⟨leaf x, by simp [hx]⟩
    · rintro ⟨q,hq⟩
      by_cases h : ancestor k q = c
      · have heq : leaf x = q := by simpa [h] using hq
        rwa [heq]
      · simp [h] at hq
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  split_ifs
  · exact hm q
  · exact MeasurableSet.empty

/-- Positivity of any occupied ancestor fiber follows from terminal
positivity and measure monotonicity; no positive cut premise is needed. -/
theorem v1092_cell_mass_pos (μ : Measure Ω) [IsFiniteMeasure μ]
    (leaf : Ω → Q) (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C) (k : ℕ) (x : Ω) :
    0 < (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal := by
  have hsub : {y | leaf y = leaf x} ⊆ {y | ancestor k (leaf y) = ancestor k (leaf x)} := by
    intro y hy
    exact congrArg (ancestor k) hy
  exact (hpos (leaf x)).trans_le (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))

/-- The mean used in the stopping rule is the actual normalized integral. -/
def v1092Mean {H : Type*} [NormedAddCommGroup H] (μ : Measure Ω)
    (leaf : Ω → Q) (ancestor : ℕ → Q → C) (z : Lp H 2 μ) : ℕ → C → ℝ :=
  v37CellAverage ancestor (fun q => (μ {x | leaf x = q}).toReal)
    (v47LeafMean μ leaf (fun x => ‖z x‖))

theorem v1092_mean_eq {H : Type*} [NormedAddCommGroup H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C) (z : Lp H 2 μ) (k : ℕ) (c : C) :
    v1092Mean μ leaf ancestor z k c = v109Average μ {x | ancestor k (leaf x) = c} z := by
  exact v47_coarse_average μ leaf hm hpos ancestor k c (fun x => ‖z x‖)
    ((Lp.memLp z).integrable (by norm_num)).norm (v1092_cell_measurable leaf hm ancestor k c)

/-- Construct the entire root representative, including the local
average caps, from the balanced measured tree and original column data.
The only geometric mass input is the equal-halving relation. The path
budget is stated almost everywhere, as in the paper. -/
theorem v1092_root_representative {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (leaf : Ω → Q) (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (j T : ℕ) (c : C) (z : Lp (V44Value n) 2 μ)
    (hhalf : ∀ k < j+T+1, ∀ x : Ω,
      (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal =
      2*(μ {y | ancestor (k+1) (leaf y) = ancestor (k+1) (leaf x)}).toReal)
    (mask : ℕ → C → Finset (Fin n)) (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ k d i, i ∈ mask k d → {x | ancestor k (leaf x) = d} ⊆ birth i)
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (hroot : ∃ x, ancestor j (leaf x) = c ∧
      v47SizeStop (fun k => v1092Mean μ leaf ancestor z k (ancestor k (leaf x))) j) :
    let cell : ℕ → Ω → C := fun k x => ancestor k (leaf x)
    let a := v1092Mean μ leaf ancestor z
    let A := v1092CutSet cell a j T c
    let u := v1092RowSet cell a j T c
    let m : V1092RowIndex cell a j T c → Finset (Fin n) := fun r => mask r.val.1.val r.val.2
    let g := v109Representative μ A u m (v44PrivateColumn φ ε)
      (fun p => v1092_cell_measurable leaf hm ancestor _ _) hφ z
    (∀ᵐ x ∂μ, cell j x ≠ c → g x = 0) ∧
    (inner ℂ g g = inner ℂ z g) ∧ (∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a j c) ∧
    (∀ r : V1092RowIndex cell a j T c,
      let ψ : Fin n → Ω → V44Value n := fun i => if i ∈ m r then (u r).indicator (v44PrivateColumn φ ε i) else 0
      let hψ : ∀ i, MemLp (ψ i) 2 μ := fun i => by
        classical
        dsimp [ψ]; split_ifs
        · exact (hφ i).indicator (v1092_cell_measurable leaf hm ancestor _ _)
        · exact MemLp.zero
      v44Projection (v44L2Columns μ ψ hψ) g = v44Projection (v44L2Columns μ ψ hψ) z) := by
  classical
  dsimp only
  let cell : ℕ → Ω → C := fun k x => ancestor k (leaf x)
  let a := v1092Mean μ leaf ancestor z
  let A := v1092CutSet cell a j T c
  let u := v1092RowSet cell a j T c
  let m : V1092RowIndex cell a j T c → Finset (Fin n) := fun r => mask r.val.1.val r.val.2
  have hmeas : ∀ k d, MeasurableSet {x | cell k x = d} := v1092_cell_measurable leaf hm ancestor
  have hrf : ∀ i k, i ≤ k → ∀ x y, cell k x = cell k y → cell i x = cell i y :=
    fun i k hik x y h => href i k hik (leaf x) (leaf y) h
  obtain ⟨hpart,hsub,hd⟩ := v1092_cut_partition cell a j T c hrf
  obtain ⟨hu,halign⟩ := v1092_row_geometry cell a j T c hrf
  have ha (k : ℕ) (d : C) : 0 ≤ a k d := by
    rw [v1092_mean_eq μ leaf hm hpos ancestor z k d]
    exact div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) ENNReal.toReal_nonneg
  have hmass (p : V1092CutIndex cell a j T c) : 0 < (μ (A p)).toReal := by
    obtain ⟨x,_,_,hx⟩ := p.property
    change 0 < (μ {y | cell (j+1+p.val.1.val) y = p.val.2}).toReal
    rw [← hx]
    exact v1092_cell_mass_pos μ leaf hpos ancestor _ x
  have hcapavg (p : V1092CutIndex cell a j T c) : v109Average μ (A p) z ≤ 4*a j c := by
    obtain ⟨x,hx,hk,hxc⟩ := p.property
    obtain ⟨y,hy,hstop⟩ := hroot
    have hs : v47SizeStop (fun k => a k (cell k x)) j :=
      (v1091_stop_prefix_congr (fun k => a k (cell k y)) (fun k => a k (cell k x)) j
        (fun k hk' => by rw [hrf k j hk' y x (hy.trans hx.symm)])).mp hstop
    -- V109.1 asks for all child inequalities. Only the initial finite
    -- prefix is used; extend the path by its last value past the cut.
    let k := v1091NextCut cell a j T x
    have hr := v1091_root_persists (fun l => a l (cell l x)) j k
      (fun i hi => v1091_no_stop_before_cut cell a j T x i hi)
    rw [(v1091_stop_iff_root _ j).mp hs] at hr
    have hlim : k ≤ T := v1091_next_cut_le cell a j T x
    have hp := v1092_cell_mass_pos μ leaf hpos ancestor (j+k+1) x
    have hc := v1091_measured_child_average μ leaf hm ancestor (fun y => ‖z y‖)
      (fun _ => norm_nonneg _) (j+k) (leaf x)
      (fun r h => href _ _ (Nat.le_succ _) r (leaf x) h) hmeas hp
      (hhalf (j+k) (by omega) x)
    have hb := v46_cut_average (fun l => a l (cell l x)) (fun l => ha l (cell l x)) (j+k) hc
    rw [hr] at hb
    change a (j+k+1) (cell (j+k+1) x) ≤ 4*a j (cell j x) at hb
    rw [show j+k+1 = j+1+k by omega, show k = p.val.1.val from hk, hxc, hx] at hb
    rw [← v1092_mean_eq μ leaf hm hpos ancestor z (j+1+p.val.1.val) p.val.2]
    exact hb
  have hbm (r : V1092RowIndex cell a j T c) (i : Fin n) (hi : i ∈ m r) : u r ⊆ birth i :=
    hbirth _ _ i hi
  have hactive (p : V1092CutIndex cell a j T c) (x : Ω) (hx : x ∈ A p) (i : Fin n)
      (hi : i ∈ v109CutMask A u m p) : x ∈ birth i := by
    simp only [v109CutMask,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    obtain ⟨r,hr,hi⟩ := hi
    exact hbm r i hi (hr hx)
  have hcard (p : V1092CutIndex cell a j T c) : ((v109CutMask A u m p).card : ℝ) ≤ D := by
    by_contra hn
    have hzero : ∀ᵐ x ∂μ, x ∉ A p := by
      filter_upwards [hpath] with x hx hmem
      exact hn (v109_cut_mask_card A u m birth p x hmem D hbm hx)
    rw [ae_iff] at hzero
    have hz : μ (A p) = 0 := by simpa using hzero
    have hh := hmass p
    rw [hz, ENNReal.toReal_zero] at hh
    exact (lt_irrefl 0 hh)
  have hbc (p : V1092CutIndex cell a j T c) : ∀ᵐ x ∂μ, x ∈ A p →
      ∀ i ∈ v109CutMask A u m p, ‖v44PrivateColumn φ ε i x‖ ≤ D := by
    filter_upwards [ae_all_iff.mpr hcol] with x hx hmem i hi
    exact hx i (hactive p x hmem i hi)
  obtain ⟨hs,he,hb⟩ := v109_private_segment_bounds μ A {x | cell j x = c} u m φ ε
    (fun p => hmeas _ _) hφ hd hsub hmass z D (a j c) (by linarith) (ha j c) hε hcapavg hcard hbc
  refine ⟨hs,he,hb,?_⟩
  intro r
  exact v109_segment_refit μ A {x | cell j x = c} u m (v44PrivateColumn φ ε)
    (fun p => hmeas _ _) hφ hd hpart hsub hu (fun r => hmeas _ _) halign r z

end V1092Measured
end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

section V1092Assembly
variable {Ω Q C : Type*} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
    [Fintype C] [DecidableEq C]

/-- The actual representative at a stopping root, and zero at every
unselected cell. No local representative is supplied as a parameter. -/
def v1092RootPiece {n : ℕ} (μ : Measure Ω) (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (ancestor : ℕ → Q → C)
    (z : Lp (V44Value n) 2 μ) (mask : ℕ → C → Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (j : Fin (N+1)) (c : C) : Lp (V44Value n) 2 μ := by
  classical
  let cell : ℕ → Ω → C := fun k x => ancestor k (leaf x)
  let a := v1092Mean μ leaf ancestor z
  exact if ∃ x, cell j.val x = c ∧ v47SizeStop (fun k => a k (cell k x)) j.val then
    v109Representative μ (v1092CutSet cell a j.val (N-j.val) c)
      (v1092RowSet cell a j.val (N-j.val) c)
      (fun r => mask r.val.1.val r.val.2) (v44PrivateColumn φ ε)
      (fun p => v1092_cell_measurable leaf hm ancestor _ _) hφ z
    else 0

/-- The paper's logarithmic moment-representative energy bound on a
balanced measured tree. All cut support, energy and average caps are
obtained from the preceding construction. The half-mass and leaf
positivity hypotheses refer only to the finite underlying geometry. -/
theorem v1092_root_energy {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ)
    (leaf : Ω → Q) (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp (V44Value n) 2 μ)
    (hhalf : ∀ k < N+1, ∀ x : Ω,
      (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal =
      2*(μ {y | ancestor (k+1) (leaf y) = ancestor (k+1) (leaf x)}).toReal)
    (mask : ℕ → C → Finset (Fin n)) (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ k d i, i ∈ mask k d → {x | ancestor k (leaf x) = d} ⊆ birth i)
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D) :
    (∑ j : Fin (N+1), ∑ c : C, ‖v1092RootPiece μ N leaf hm ancestor z mask φ ε hφ j c‖^2) ≤
      (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
  classical
  let cell : ℕ → Ω → C := fun k x => ancestor k (leaf x)
  let a := v1092Mean μ leaf ancestor z
  let g := v1092RootPiece μ N leaf hm ancestor z mask φ ε hφ
  have ha (k : ℕ) (c : C) : 0 ≤ a k c := by
    rw [v1092_mean_eq μ leaf hm hpos ancestor z k c]
    exact div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) ENNReal.toReal_nonneg
  have hlocal (j : Fin (N+1)) (c : C) :
      (∀ᵐ x ∂μ, cell j.val x ≠ c → g j c x = 0) ∧
      (inner ℂ (g j c) (g j c) = inner ℂ z (g j c)) ∧
      (∀ᵐ x ∂μ, ‖g j c x‖ ≤ 4*D^5*a j.val c) := by
    by_cases hs : ∃ x, cell j.val x = c ∧ v47SizeStop (fun k => a k (cell k x)) j.val
    · have h := v1092_root_representative μ leaf hm hpos ancestor href j.val (N-j.val) c z
        (fun k hk x => hhalf k (by have hj := j.isLt; omega) x)
        mask birth φ ε hφ D hD hε hbirth hpath hcol hs
      have hg : g j c = v109Representative μ (v1092CutSet cell a j.val (N-j.val) c)
          (v1092RowSet cell a j.val (N-j.val) c) (fun r => mask r.val.1.val r.val.2)
          (v44PrivateColumn φ ε) (fun p => v1092_cell_measurable leaf hm ancestor _ _) hφ z := by
        dsimp [g,v1092RootPiece]
        rw [if_pos hs]
      rw [hg]
      exact ⟨h.1,h.2.1,h.2.2.1⟩
    · have hg : g j c = 0 := by
        dsimp [g,v1092RootPiece]
        rw [if_neg hs]
      rw [hg]
      have hz : (fun x => (0 : Lp (V44Value n) 2 μ) x) =ᵐ[μ] (fun _ => (0:V44Value n)) := Lp.coeFn_zero
      refine ⟨?_,by simp,?_⟩
      · filter_upwards [hz] with x hx _
        exact hx
      · filter_upwards [hz] with x hx
        rw [hx,norm_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith : 0 ≤ D) _)) (ha _ _)
  have he := v1091_measured_root_energy μ N leaf hm ancestor href z g D hD
    (fun j c => (hlocal j c).1) (fun j c => (hlocal j c).2.1)
    (fun j c => by filter_upwards [(hlocal j c).2.2] with x hx _; exact hx)
  have hsel (j : Fin (N+1)) (c : C) : v1091SelectedPiece μ cell a j.val (g j) c = g j c := by
    by_cases hs : ∃ x, cell j.val x = c ∧ v47SizeStop (fun k => a k (cell k x)) j.val
    · simp [v1091SelectedPiece,hs]
    · have hg : g j c = 0 := by
        dsimp [g,v1092RootPiece]
        rw [if_neg hs]
      simp [v1091SelectedPiece,hs,hg]
  change (∑ j : Fin (N+1), ∑ c : C, ‖v1091SelectedPiece μ cell a j.val (g j) c‖^2) ≤ _ at he
  simpa only [hsel,g] using he

end V1092Assembly

section V1092Lebesgue
/-- The mass of a nonempty half-open subinterval in the root-restricted
Lebesgue measure is its length. This is geometry, not a bound on f. -/
theorem v1092_interval_mass (J : Set ℝ) (l r : ℝ) (hlr : l ≤ r)
    (hsub : Set.Ico l r ⊆ J) :
    ((volume.restrict J) (Set.Ico l r)).toReal = r-l := by
  rw [Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]

/-- Both actual dyadic children have half the parent mass in the ambient
root measure. Applied to identified cell fibers, this discharges the
balanced-tree mass relation of the preceding energy theorem. -/
theorem v1092_interval_half_mass (J : Set ℝ) (l r : ℝ) (hlr : l < r)
    (hsub : Set.Ico l r ⊆ J) :
    let m := (l+r)/2
    ((volume.restrict J) (Set.Ico l r)).toReal =
      2*((volume.restrict J) (Set.Ico l m)).toReal ∧
    ((volume.restrict J) (Set.Ico l r)).toReal =
      2*((volume.restrict J) (Set.Ico m r)).toReal := by
  dsimp only
  have hleft : Set.Ico l ((l+r)/2) ⊆ Set.Ico l r := by
    intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩
  have hright : Set.Ico ((l+r)/2) r ⊆ Set.Ico l r := by
    intro x hx; exact ⟨by linarith [hx.1],hx.2⟩
  rw [v1092_interval_mass J l r hlr.le hsub,
      v1092_interval_mass J l ((l+r)/2) (by linarith) (hleft.trans hsub),
      v1092_interval_mass J ((l+r)/2) r (by linarith) (hright.trans hsub)]
  constructor <;> ring
end V1092Lebesgue
end OpenAI086

/-! V110 preliminary: private-coordinate motion and restart energy in
actual L², with no global label-count bound. The remaining premise is
identification of the stage increments with the genuine anchor histories.
This is not yet the construction of the anchor partitions. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- Private-coordinate motion uses only the lower amplitude bound. In
particular it does not require the false global hypothesis n ≤ D. -/
theorem v110_private_motion_sq {Ω : Type*} {n : ℕ}
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ) (c d : Fin n → ℂ)
    (D b : ℝ) (hD : 0 < D) (hb : 0 ≤ b) (hε : ∀ i, 1/D ≤ ε i)
    (hm : b ≤ v42L2Norm (c-d)) (x : Ω) :
    (D⁻¹*b)^2 ≤ ‖(∑ i, c i • v44PrivateColumn φ ε i x) -
      (∑ i, d i • v44PrivateColumn φ ε i x)‖^2 := by
  have hsum : (∑ i, c i • v44PrivateColumn φ ε i x) -
      (∑ i, d i • v44PrivateColumn φ ε i x) =
      ∑ i, (c-d) i • v44PrivateColumn φ ε i x := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [sub_smul]
  have hn : ‖∑ i, (c-d) i • v44PrivateColumn φ ε i x‖ =
      v42L2Norm (v42Synthesis (φ x) ε (c-d)) := by
    simpa only [EuclideanSpace.norm_eq,v44_private_synthesis_coords,v42L2Norm]
  have hl := private_energy_lower_bound ε (fun i => ‖(c-d) i‖) D hD hε
  simp only [mul_pow] at hl
  have hEq : (∑ i, (‖(c-d) i‖/D)^2) = (∑ i, ‖(c-d) i‖^2)/D^2 := by
    simp only [div_pow,Finset.sum_div]
  rw [hEq] at hl
  have hsq : b^2 ≤ (v42L2Norm (c-d))^2 := (sq_le_sq₀ hb (v42_l2_nonneg _)).mpr hm
  calc
    (D⁻¹*b)^2 = b^2/D^2 := by ring
    _ ≤ (v42L2Norm (c-d))^2/D^2 := div_le_div_of_nonneg_right hsq (sq_nonneg D)
    _ ≤ _ := by
      rw [hsum,hn,v42_synthesis_energy,v42_l2_sq]
      linarith [sq_nonneg ‖∑ i, (c-d) i * φ x i‖]

/-- A pointwise bound on a representative gives the exact restricted
L² energy cap used in the length/energy restart packing argument. -/
theorem v110_restricted_energy_cap {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (g : Lp H 2 μ) (B : ℝ) (hb : 0 ≤ B)
    (hcap : ∀ᵐ x ∂μ, x ∈ R → ‖g x‖ ≤ B) :
    ‖v23RestrictL2 μ R hR g‖^2 ≤ B^2*(μ R).toReal := by
  let z := v23RestrictL2 μ R hR g
  have hi : Integrable (fun x => ‖z x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp z).1).mp (Lp.memLp z)
  have h := integral_mono_ae hi ((integrable_const (B^2)).indicator hR) (by
    filter_upwards [v23_restrict_ae μ R hR g,hcap] with x hx hbound
    change ‖z x‖^2 ≤ R.indicator (fun _ => B^2) x
    rw [hx]
    by_cases hmem : x ∈ R
    · rw [Set.indicator_of_mem hmem,Set.indicator_of_mem hmem]
      exact (sq_le_sq₀ (norm_nonneg _) hb).mpr (hbound hmem)
    · rw [Set.indicator_of_notMem hmem,Set.indicator_of_notMem hmem]
      simp)
  rw [integral_indicator hR,integral_const] at h
  rw [v98_L2_norm_sq_integral μ]
  simpa [Measure.real,smul_eq_mul,mul_comm,z] using h

/-- Integrated cost of T actual L² increments on the restart union.
The lower bound is a.e., not a pointwise assumption on arbitrary chosen
representatives of equivalence classes. -/
theorem v110_increment_cost {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (T : ℕ) (δ : Fin T → Lp H 2 μ) (B : ℝ)
    (hlarge : ∀ k, ∀ᵐ x ∂μ, x ∈ R → B^2 ≤ ‖δ k x‖^2) :
    (T:ℝ)*B^2*(μ R).toReal ≤ ∑ k, ‖δ k‖^2 := by
  have hstep (k : Fin T) : B^2*(μ R).toReal ≤ ‖δ k‖^2 := by
    have hi : Integrable (fun x => ‖δ k x‖^2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (δ k)).1).mp (Lp.memLp (δ k))
    have h := integral_mono_ae ((integrable_const (B^2)).indicator hR) hi (by
      filter_upwards [hlarge k] with x hx
      by_cases hmem : x ∈ R
      · rw [Set.indicator_of_mem hmem]; exact hx hmem
      · rw [Set.indicator_of_notMem hmem]; positivity)
    rw [integral_indicator hR,integral_const] at h
    rw [v98_L2_norm_sq_integral μ]
    simpa [Measure.real,smul_eq_mul,mul_comm] using h
  calc
    _ = ∑ _k : Fin T, B^2*(μ R).toReal := by simp [mul_assoc]
    _ ≤ _ := Finset.sum_le_sum (fun k _ => hstep k)

/-- Both restart budgets follow for actual L² data. The a.e. synthesis
identification and the L² variation inequality are explicit remaining
anchor-construction premises. The representative cap and private
amplitude lower bound are the only quantitative column inputs. -/
theorem v110_restart_budgets {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (R S : Set Ω)
    (hR : MeasurableSet R) (hS : MeasurableSet S) (T : ℕ) (hT : 0 < T)
    (g : Lp (V44Value n) 2 μ) (δ : Fin T → Lp (V44Value n) 2 μ)
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (c d : Fin T → Ω → Fin n → ℂ) (D a τ V : ℝ)
    (hD : 0 < D) (ha : 0 < a) (hτ : 0 < τ) (hV : 0 ≤ V)
    (hε : ∀ i, 1/D ≤ ε i)
    (hcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a)
    (hmove : ∀ k, ∀ᵐ x ∂μ, x ∈ S → τ*a ≤ v42L2Norm (c k x-d k x))
    (hsyn : ∀ k, ∀ᵐ x ∂μ, x ∈ S → δ k x =
      (∑ i, c k x i • v44PrivateColumn φ ε i x) -
        (∑ i, d k x i • v44PrivateColumn φ ε i x))
    (hvariation : (∑ k, ‖δ k‖^2) ≤ V*‖v23RestrictL2 μ R hR g‖^2) :
    (μ S).toReal ≤ (V*(4*D^5)^2/((T:ℝ)*(D⁻¹*τ)^2))*(μ R).toReal ∧
    ‖v23RestrictL2 μ S hS g‖^2 ≤ (V*(4*D^5)^2/((T:ℝ)*(D⁻¹*τ)^2))*
      ‖v23RestrictL2 μ R hR g‖^2 := by
  have hlarge (k : Fin T) : ∀ᵐ x ∂μ, x ∈ S → (D⁻¹*τ*a)^2 ≤ ‖δ k x‖^2 := by
    filter_upwards [hmove k,hsyn k] with x hm hs hmem
    rw [hs hmem,show D⁻¹*τ*a = D⁻¹*(τ*a) by ring]
    exact v110_private_motion_sq φ ε (c k x) (d k x) D (τ*a) hD
      (mul_nonneg hτ.le ha.le) hε (hm hmem) x
  have hcost := (v110_increment_cost μ S hS T δ (D⁻¹*τ*a) hlarge).trans hvariation
  have hstep : ((T:ℝ)*(D⁻¹*τ)^2)*a^2*(μ S).toReal ≤ V*‖v23RestrictL2 μ R hR g‖^2 := by
    convert hcost using 1 <;> ring
  have hcapR : ‖v23RestrictL2 μ R hR g‖^2 ≤ (4*D^5)^2*a^2*(μ R).toReal := by
    have h := v110_restricted_energy_cap μ R hR g (4*D^5*a) (by positivity)
      (by filter_upwards [hcap] with x hx _; exact hx)
    simpa only [mul_pow] using h
  have hcapS : ‖v23RestrictL2 μ S hS g‖^2 ≤ (4*D^5)^2*a^2*(μ S).toReal := by
    have h := v110_restricted_energy_cap μ S hS g (4*D^5*a) (by positivity)
      (by filter_upwards [hcap] with x hx _; exact hx)
    simpa only [mul_pow] using h
  have hcostpos : 0 < (T:ℝ)*(D⁻¹*τ)^2 := by
    have ht : 0 < (T:ℝ) := by exact_mod_cast hT
    positivity
  exact v20_anchor_restart_budgets (μ S).toReal (μ R).toReal
    ‖v23RestrictL2 μ R hR g‖^2 ‖v23RestrictL2 μ S hS g‖^2 a (4*D^5)
    ((T:ℝ)*(D⁻¹*τ)^2) V hcostpos ha hV hstep hcapR hcapS

end OpenAI086

/-! Concrete Lebesgue dyadic root: label points by their successive
left/right decisions, not by samples of the input. The ambient measure is
volume restricted to an arbitrary half-open root. All Boolean leaf words
have positive mass. This is the intended concrete geometry instantiation
of the V109.2 measured-tree theorem. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def v1092Width (r : ℝ) (k : ℕ) : ℝ := r/(2:ℝ)^k

theorem v1092_width_pos (r : ℝ) (hr : 0 < r) (k : ℕ) : 0 < v1092Width r k := by
  unfold v1092Width
  positivity

theorem v1092_width_succ (r : ℝ) (k : ℕ) : v1092Width r k = 2*v1092Width r (k+1) := by
  unfold v1092Width
  rw [pow_succ]
  field_simp <;> ring

noncomputable def v1092PathLeft (l r : ℝ) (p : ℕ → Bool) : ℕ → ℝ
  | 0 => l
  | k+1 => if p k then v1092PathLeft l r p k + v1092Width r (k+1)
      else v1092PathLeft l r p k

noncomputable def v1092WalkLeft (l r x : ℝ) : ℕ → ℝ
  | 0 => l
  | k+1 => if x < v1092WalkLeft l r x k + v1092Width r (k+1) then
      v1092WalkLeft l r x k else v1092WalkLeft l r x k + v1092Width r (k+1)

noncomputable def v1092WalkBit (l r x : ℝ) (k : ℕ) : Bool :=
  if x < v1092WalkLeft l r x k + v1092Width r (k+1) then false else true

noncomputable def v1092PathInterval (l r : ℝ) (p : ℕ → Bool) (k : ℕ) : Set ℝ :=
  Set.Ico (v1092PathLeft l r p k) (v1092PathLeft l r p k + v1092Width r k)

theorem v1092_path_left_congr (l r : ℝ) (p q : ℕ → Bool) (k : ℕ)
    (h : ∀ i < k, p i = q i) : v1092PathLeft l r p k = v1092PathLeft l r q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [v1092PathLeft,v1092PathLeft,h k (by omega),ih (fun i hi => h i (by omega))]

theorem v1092_walk_left_eq (l r x : ℝ) (k : ℕ) :
    v1092PathLeft l r (v1092WalkBit l r x) k = v1092WalkLeft l r x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [v1092PathLeft,v1092WalkLeft,ih]
    unfold v1092WalkBit
    split_ifs <;> simp_all

theorem v1092_path_interval_subset_parent (l r : ℝ) (hr : 0 < r)
    (p : ℕ → Bool) (k : ℕ) :
    v1092PathInterval l r p (k+1) ⊆ v1092PathInterval l r p k := by
  have hw := v1092_width_succ r k
  have hpos := v1092_width_pos r hr (k+1)
  intro x hx
  change v1092PathLeft l r p (k+1) ≤ x ∧
    x < v1092PathLeft l r p (k+1)+v1092Width r (k+1) at hx
  change v1092PathLeft l r p k ≤ x ∧ x < v1092PathLeft l r p k+v1092Width r k
  rw [v1092PathLeft] at hx
  cases h : p k <;> simp [h] at hx <;>
    constructor <;> linarith [hx.1,hx.2]

theorem v1092_path_interval_subset_root (l r : ℝ) (hr : 0 < r)
    (p : ℕ → Bool) (k : ℕ) : v1092PathInterval l r p k ⊆ Set.Ico l (l+r) := by
  induction k with
  | zero => simp [v1092PathInterval,v1092PathLeft,v1092Width]
  | succ k ih => exact (v1092_path_interval_subset_parent l r hr p k).trans ih

/-- A root point belongs to the depth-k dyadic interval if and only if
its first k decisions agree with the interval's path. -/
theorem v1092_path_interval_iff (l r x : ℝ) (hr : 0 < r)
    (hx : x ∈ Set.Ico l (l+r)) (p : ℕ → Bool) (k : ℕ) :
    x ∈ v1092PathInterval l r p k ↔ ∀ i < k, v1092WalkBit l r x i = p i := by
  induction k with
  | zero => simpa [v1092PathInterval,v1092PathLeft,v1092Width] using hx
  | succ k ih =>
    have hw := v1092_width_succ r k
    have hpos := v1092_width_pos r hr (k+1)
    constructor
    · intro hchild
      have hpar := v1092_path_interval_subset_parent l r hr p k hchild
      have hpre := ih.mp hpar
      have hleft : v1092WalkLeft l r x k = v1092PathLeft l r p k :=
        (v1092_walk_left_eq l r x k).symm.trans (v1092_path_left_congr l r _ p k hpre)
      intro i hi
      by_cases he : i = k
      · subst i
        change v1092PathLeft l r p (k+1) ≤ x ∧
          x < v1092PathLeft l r p (k+1)+v1092Width r (k+1) at hchild
        rw [v1092PathLeft] at hchild
        unfold v1092WalkBit
        rw [hleft]
        cases hp : p k
        · simp [hp] at hchild
          rw [if_pos hchild.2]
        · simp [hp] at hchild
          rw [if_neg (not_lt.mpr hchild.1)]
      · exact hpre i (by omega)
    · intro hpre
      have hpar := ih.mpr (fun i hi => hpre i (by omega))
      have hleft : v1092WalkLeft l r x k = v1092PathLeft l r p k :=
        (v1092_walk_left_eq l r x k).symm.trans
          (v1092_path_left_congr l r _ p k (fun i hi => hpre i (by omega)))
      have hb := hpre k (by omega)
      unfold v1092WalkBit at hb
      rw [hleft] at hb
      change v1092PathLeft l r p k ≤ x ∧ x < v1092PathLeft l r p k+v1092Width r k at hpar
      change v1092PathLeft l r p (k+1) ≤ x ∧
        x < v1092PathLeft l r p (k+1)+v1092Width r (k+1)
      rw [v1092PathLeft]
      cases hp : p k
      · have h : x < v1092PathLeft l r p k + v1092Width r (k+1) := by
          by_contra hn
          simp [hn,hp] at hb
        simpa [hp] using (show v1092PathLeft l r p k ≤ x ∧ x < v1092PathLeft l r p k+v1092Width r (k+1) from ⟨hpar.1,h⟩)
      · have h : ¬ x < v1092PathLeft l r p k + v1092Width r (k+1) := by
          intro ht
          simp [ht,hp] at hb
        simpa [hp] using (show v1092PathLeft l r p k+v1092Width r (k+1) ≤ x ∧
          x < v1092PathLeft l r p k+v1092Width r (k+1)+v1092Width r (k+1) from
          ⟨le_of_not_gt h,by linarith [hpar.2]⟩)

/-- All Boolean words of a fixed length index the actual terminal cells.
Points outside the ambient root are assigned the zero word; this changes
no mass in the root-restricted Lebesgue measure. -/
noncomputable def v1092RealLeaf (l r : ℝ) (L : ℕ) (x : ℝ) : Fin L → Bool :=
  if x ∈ Set.Ico l (l+r) then fun i => v1092WalkBit l r x i.val else fun _ => false

noncomputable def v1092WordPath {L : ℕ} (p : Fin L → Bool) (i : ℕ) : Bool :=
  if h : i < L then p ⟨i,h⟩ else false

noncomputable def v1092WordAncestor {L : ℕ} (k : ℕ) (p : Fin L → Bool) : Fin L → Bool :=
  fun i => if i.val < k then p i else false

theorem v1092_word_refines {L : ℕ} : ∀ i j, i ≤ j → ∀ p q : Fin L → Bool,
    v1092WordAncestor j p = v1092WordAncestor j q →
    v1092WordAncestor i p = v1092WordAncestor i q := by
  intro i j hij p q he
  funext t
  by_cases ht : t.val < i
  · have ht' : t.val < j := lt_of_lt_of_le ht hij
    have h := congrFun he t
    simpa [v1092WordAncestor,ht,ht'] using h
  · simp [v1092WordAncestor,ht]

/-- The ancestor fiber, intersected with the ambient root, is exactly the
specified half-open dyadic interval, including the endpoint convention. -/
theorem v1092_real_fiber_inter {L : ℕ} (l r : ℝ) (hr : 0 < r) (k : ℕ) (hk : k ≤ L)
    (p : Fin L → Bool) :
    {x | v1092WordAncestor k (v1092RealLeaf l r L x) = v1092WordAncestor k p} ∩ Set.Ico l (l+r) =
      v1092PathInterval l r (v1092WordPath p) k := by
  ext x
  constructor
  · rintro ⟨he,hx⟩
    apply (v1092_path_interval_iff l r x hr hx _ k).mpr
    intro i hi
    have hiL : i < L := hi.trans_le hk
    have h := congrFun he ⟨i,hiL⟩
    simpa [v1092RealLeaf,hx,v1092WordAncestor,hi,v1092WordPath,hiL] using h
  · intro hx
    have hroot := v1092_path_interval_subset_root l r hr _ k hx
    refine ⟨?_,hroot⟩
    change v1092WordAncestor k (v1092RealLeaf l r L x) = v1092WordAncestor k p
    funext i
    by_cases hi : i.val < k
    · have h := (v1092_path_interval_iff l r x hr hroot _ k).mp hx i.val hi
      simpa [v1092RealLeaf,hroot,v1092WordAncestor,hi,v1092WordPath,i.isLt] using h
    · simp [v1092WordAncestor,hi]

/-- A terminal fiber is the actual leaf interval plus, for the zero word
only, the complement of the root. This proves global measurability. -/
theorem v1092_real_leaf_measurable (l r : ℝ) (hr : 0 < r) (L : ℕ) (p : Fin L → Bool) :
    MeasurableSet {x | v1092RealLeaf l r L x = p} := by
  classical
  have hid (q : Fin L → Bool) : v1092WordAncestor L q = q := by
    funext i; simp [v1092WordAncestor,i.isLt]
  have he := v1092_real_fiber_inter l r hr L le_rfl p
  simp only [hid] at he
  have hset : {x | v1092RealLeaf l r L x = p} =
      v1092PathInterval l r (v1092WordPath p) L ∪
        (if (fun _ : Fin L => false) = p then (Set.Ico l (l+r))ᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ Set.Ico l (l+r)
    · have hiff : x ∈ {x | v1092RealLeaf l r L x = p} ↔
          x ∈ v1092PathInterval l r (v1092WordPath p) L := by
        rw [← he]; simp [hx]
      simp only [Set.mem_union]
      rw [hiff]
      split_ifs <;> simp [hx]
    · have hn : x ∉ v1092PathInterval l r (v1092WordPath p) L :=
        fun h => hx (v1092_path_interval_subset_root l r hr _ L h)
      by_cases hz : (fun _ : Fin L => false) = p <;> simp [v1092RealLeaf,hx,hn,hz]
  rw [hset]
  apply MeasurableSet.union measurableSet_Ico
  split_ifs
  · exact measurableSet_Ico.compl
  · exact MeasurableSet.empty

/-- Exact measured mass of every occupied ancestor, independent of the
particular terminal point used to specify the ancestor. -/
theorem v1092_real_ancestor_mass {L : ℕ} (l r : ℝ) (hr : 0 < r) (k : ℕ) (hk : k ≤ L)
    (p : Fin L → Bool) :
    ((volume.restrict (Set.Ico l (l+r)))
      {x | v1092WordAncestor k (v1092RealLeaf l r L x) = v1092WordAncestor k p}).toReal =
        v1092Width r k := by
  have hm := v1092_cell_measurable (v1092RealLeaf l r L)
    (v1092_real_leaf_measurable l r hr L) v1092WordAncestor k (v1092WordAncestor k p)
  rw [Measure.restrict_apply hm,v1092_real_fiber_inter l r hr k hk p]
  unfold v1092PathInterval
  rw [Real.volume_Ico]
  rw [show v1092PathLeft l r (v1092WordPath p) k+v1092Width r k-
    v1092PathLeft l r (v1092WordPath p) k = v1092Width r k by ring]
  exact ENNReal.toReal_ofReal (v1092_width_pos r hr k).le

/-- All terminal words have positive Lebesgue mass; the last generation
is not a collection of point masses. -/
theorem v1092_real_leaf_mass (l r : ℝ) (hr : 0 < r) (L : ℕ) (p : Fin L → Bool) :
    0 < ((volume.restrict (Set.Ico l (l+r))) {x | v1092RealLeaf l r L x = p}).toReal := by
  have h := v1092_real_ancestor_mass l r hr L le_rfl p
  have hid (q : Fin L → Bool) : v1092WordAncestor L q = q := by
    funext i; simp [v1092WordAncestor,i.isLt]
  simp only [hid] at h
  rw [h]
  exact v1092_width_pos r hr L

/-- Actual root-restricted Lebesgue geometry, with a full finite terminal
partition at depth N+1, satisfies the balanced measured-tree hypotheses. -/
theorem v1092_real_half_mass (l r : ℝ) (hr : 0 < r) (N k : ℕ) (hk : k < N+1) (x : ℝ) :
    ((volume.restrict (Set.Ico l (l+r)))
      {y | v1092WordAncestor k (v1092RealLeaf l r (N+1) y) =
        v1092WordAncestor k (v1092RealLeaf l r (N+1) x)}).toReal =
    2*((volume.restrict (Set.Ico l (l+r)))
      {y | v1092WordAncestor (k+1) (v1092RealLeaf l r (N+1) y) =
        v1092WordAncestor (k+1) (v1092RealLeaf l r (N+1) x)}).toReal := by
  rw [v1092_real_ancestor_mass l r hr k hk.le,
    v1092_real_ancestor_mass l r hr (k+1) (by omega)]
  exact v1092_width_succ r k

/-- Final concrete spatial moment-energy candidate on an arbitrary
Lebesgue dyadic root. Only the original column-system data are supplied,
not cut families, moment representatives, or balanced-tree mass facts. -/
theorem v1092_real_root_energy {n : ℕ} (l r : ℝ) (hr : 0 < r) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+r)))
    (z : Lp (V44Value n) 2 μ)
    (mask : ℕ → (Fin (N+1) → Bool) → Finset (Fin n)) (birth : Fin n → Set ℝ)
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ k d i, i ∈ mask k d →
      {x | v1092WordAncestor k (v1092RealLeaf l r (N+1) x) = d} ∩ Set.Ico l (l+r) ⊆ birth i)
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D) :
    (∑ j : Fin (N+1), ∑ c : Fin (N+1) → Bool,
      ‖v1092RootPiece μ N (v1092RealLeaf l r (N+1))
        (v1092_real_leaf_measurable l r hr (N+1)) v1092WordAncestor z mask φ ε hφ j c‖^2) ≤
      (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
  classical
  -- Outside-root points carry no measure. Extending births there lets
  -- the abstract cut construction use literal set inclusions without
  -- strengthening the paper's assumptions inside the root.
  let J := Set.Ico l (l+r)
  let B : Fin n → Set ℝ := fun i => birth i ∪ Jᶜ
  have hJ : ∀ᵐ x ∂μ, x ∈ J := by
    rw [hμ]
    exact ae_restrict_mem measurableSet_Ico
  have hB (k : ℕ) (d : Fin (N+1) → Bool) (i : Fin n) (hi : i ∈ mask k d) :
      {x | v1092WordAncestor k (v1092RealLeaf l r (N+1) x) = d} ⊆ B i := by
    intro x hx
    by_cases hj : x ∈ J
    · exact Or.inl (hbirth k d i hi ⟨hx,hj⟩)
    · exact Or.inr hj
  have hpathB : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ B i)).card : ℝ) ≤ D := by
    filter_upwards [hJ,hpath] with x hx hb
    have he : (Finset.univ.filter (fun i => x ∈ B i)) =
        (Finset.univ.filter (fun i => x ∈ birth i)) := by
      ext i; simp [B,hx]
    rw [he]; exact hb
  have hcolB (i : Fin n) : ∀ᵐ x ∂μ, x ∈ B i → ‖v44PrivateColumn φ ε i x‖ ≤ D := by
    filter_upwards [hJ,hcol i] with x hx hb hmem
    exact hb (by simpa [B,hx] using hmem)
  exact v1092_root_energy μ N (v1092RealLeaf l r (N+1))
    (v1092_real_leaf_measurable l r hr (N+1))
    (fun q => by rw [hμ]; exact v1092_real_leaf_mass l r hr (N+1) q)
    v1092WordAncestor v1092_word_refines z
    (fun k hk x => by rw [hμ]; exact v1092_real_half_mass l r hr N k hk x)
    mask B φ ε hφ D hD hε hB hpathB hcolB

end OpenAI086

/-! V110: first-motion anchor stages on a refining spatial partition.
The terminal predicate represents the cut cells of a size segment.
Once a path reaches a terminal cut, its stage atom is frozen. The
coefficient field is an input here: identifying it with the last-layer
coefficients of the actual local projection products remains open. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

section V110Stages
variable {Ω C X : Type*} [NormedAddCommGroup X]

noncomputable def v110NextDepth (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω) : ℕ :=
  if d < L ∧ ¬ terminal d (cell d x) then
    d+1+v21FirstStop (fun k y => cell (d+1+k) y)
      (fun k c => terminal (d+1+k) c ∨ b < ‖coeff (d+1+k) c-coeff d (cell d x)‖)
      (L-(d+1)) x
  else d

theorem v110_next_ge (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω) :
    d ≤ v110NextDepth cell coeff terminal b L d x := by
  unfold v110NextDepth
  split_ifs <;> omega

theorem v110_next_le (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω) (hd : d ≤ L) :
    v110NextDepth cell coeff terminal b L d x ≤ L := by
  unfold v110NextDepth
  split_ifs with h
  · have hh := v21_first_stop_horizon (fun k y => cell (d+1+k) y)
      (fun k c => terminal (d+1+k) c ∨ b < ‖coeff (d+1+k) c-coeff d (cell d x)‖)
      (L-(d+1)) x
    have := h.1
    omega
  · exact hd

/-- The next anchor/terminal cut is a whole cell; the coefficient at the
old anchor agrees on every point of the new atom. -/
theorem v110_next_constant (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (x y : Ω)
    (he : cell (v110NextDepth cell coeff terminal b L d x) y =
      cell (v110NextDepth cell coeff terminal b L d x) x) :
    v110NextDepth cell coeff terminal b L d y = v110NextDepth cell coeff terminal b L d x := by
  have hd := href d _ (v110_next_ge cell coeff terminal b L d x) y x he
  by_cases h : d < L ∧ ¬ terminal d (cell d x)
  · have hy : d < L ∧ ¬ terminal d (cell d y) := by rw [hd]; exact h
    let stop : ℕ → C → Prop := fun k c => terminal (d+1+k) c ∨
      b < ‖coeff (d+1+k) c-coeff d (cell d x)‖
    let shifted : ℕ → Ω → C := fun k z => cell (d+1+k) z
    let k := v21FirstStop shifted stop (L-(d+1)) x
    have hnx : v110NextDepth cell coeff terminal b L d x = d+1+k := by
      simp [v110NextDepth,h,k,shifted,stop]
    have hny : v110NextDepth cell coeff terminal b L d y =
        d+1+v21FirstStop shifted stop (L-(d+1)) y := by
      simp [v110NextDepth,hy,hd,shifted,stop]
    have hconst := v21_first_stop_constant_on_cut shifted stop (L-(d+1))
      (fun i j hij a z heq => href _ _ (by omega) a z heq) x y
      (by rw [hnx] at he; exact he.symm)
    rw [hny,hnx,hconst]
  · have hy : ¬ (d < L ∧ ¬ terminal d (cell d y)) := by rw [hd]; exact h
    simp [v110NextDepth,h,hy]

/-- Stage depths start at an attempt root and are recursively advanced
only at the first motion or terminal cut. -/
noncomputable def v110StageDepth (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω) : ℕ → ℕ
  | 0 => s
  | k+1 => v110NextDepth cell coeff terminal b L
      (v110StageDepth cell coeff terminal b L s x k) x

theorem v110_stage_le (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L) (x : Ω) (k : ℕ) :
    v110StageDepth cell coeff terminal b L s x k ≤ L := by
  induction k with
  | zero => exact hs
  | succ k ih => exact v110_next_le cell coeff terminal b L _ x ih

theorem v110_stage_ge (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω) (k : ℕ) :
    v110StageDepth cell coeff terminal b L s x k ≤
      v110StageDepth cell coeff terminal b L s x (k+1) :=
  v110_next_ge cell coeff terminal b L _ x

/-- A stage atom is the entire current anchor/cut cell, not a union of
unrelated terminal paths with a common generation number. -/
theorem v110_stage_constant (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (k : ℕ) (x y : Ω)
    (he : cell (v110StageDepth cell coeff terminal b L s x k) y =
      cell (v110StageDepth cell coeff terminal b L s x k) x) :
    v110StageDepth cell coeff terminal b L s y k = v110StageDepth cell coeff terminal b L s x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := href _ _ (v110_stage_ge cell coeff terminal b L s x k) y x he
    have hd := ih hp
    change v110NextDepth cell coeff terminal b L
      (v110StageDepth cell coeff terminal b L s y k) y =
      v110NextDepth cell coeff terminal b L (v110StageDepth cell coeff terminal b L s x k) x
    rw [hd]
    exact v110_next_constant cell coeff terminal b L _ href x y he

noncomputable def v110StageLabel (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L) (k : ℕ) (x : Ω) : Fin (L+1) × C :=
  (⟨v110StageDepth cell coeff terminal b L s x k,
      Nat.lt_succ_of_le (v110_stage_le cell coeff terminal b L s hs x k)⟩,
    cell (v110StageDepth cell coeff terminal b L s x k) x)

theorem v110_stage_fiber (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (k : ℕ) (x y : Ω) :
    v110StageLabel cell coeff terminal b L s hs k y = v110StageLabel cell coeff terminal b L s hs k x ↔
      cell (v110StageDepth cell coeff terminal b L s x k) y =
      cell (v110StageDepth cell coeff terminal b L s x k) x := by
  constructor
  · intro h
    have hd := congrArg (fun a : Fin (L+1) × C => a.1.val) h
    have hc := congrArg Prod.snd h
    change v110StageDepth cell coeff terminal b L s y k = v110StageDepth cell coeff terminal b L s x k at hd
    change cell (v110StageDepth cell coeff terminal b L s y k) y =
      cell (v110StageDepth cell coeff terminal b L s x k) x at hc
    rwa [hd] at hc
  · intro h
    have hd := v110_stage_constant cell coeff terminal b L s href k x y h
    apply Prod.ext
    · exact Fin.ext hd
    · change cell (v110StageDepth cell coeff terminal b L s y k) y =
        cell (v110StageDepth cell coeff terminal b L s x k) x
      rw [hd]; exact h

/-- The actual stage partitions refine, with the last terminal atom
retained unchanged, as required by the nested-prefix estimate. -/
theorem v110_stage_refines (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (k : ℕ) (x y : Ω)
    (he : v110StageLabel cell coeff terminal b L s hs (k+1) y =
      v110StageLabel cell coeff terminal b L s hs (k+1) x) :
    v110StageLabel cell coeff terminal b L s hs k y = v110StageLabel cell coeff terminal b L s hs k x := by
  apply (v110_stage_fiber cell coeff terminal b L s hs href k x y).2
  exact href _ _ (v110_stage_ge cell coeff terminal b L s x k) y x
    ((v110_stage_fiber cell coeff terminal b L s hs href (k+1) x y).1 he)

/-- A retained nonterminal point has coefficient motion at most the
threshold until the next first-motion cut. -/
theorem v110_before_next_small (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω)
    (n : ℕ) (hd : d < n) (hn : n < v110NextDepth cell coeff terminal b L d x) :
    ¬ terminal n (cell n x) ∧ ‖coeff n (cell n x)-coeff d (cell d x)‖ ≤ b := by
  by_cases ha : d < L ∧ ¬ terminal d (cell d x)
  · let k := n-(d+1)
    let shifted : ℕ → Ω → C := fun j y => cell (d+1+j) y
    let stop : ℕ → C → Prop := fun j c => terminal (d+1+j) c ∨
      b < ‖coeff (d+1+j) c-coeff d (cell d x)‖
    have hk : d+1+k = n := by dsimp [k]; omega
    have hnext : v110NextDepth cell coeff terminal b L d x =
        d+1+v21FirstStop shifted stop (L-(d+1)) x := by simp [v110NextDepth,ha,shifted,stop]
    have hlt : k < v21FirstStop shifted stop (L-(d+1)) x := by rw [hnext] at hn; omega
    have hh := v21_no_earlier_stop shifted stop (L-(d+1)) x k hlt
    change ¬ (terminal (d+1+k) (cell (d+1+k) x) ∨
      b < ‖coeff (d+1+k) (cell (d+1+k) x)-coeff d (cell d x)‖) at hh
    rw [hk] at hh
    exact ⟨fun h => hh (Or.inl h),le_of_not_gt (fun h => hh (Or.inr h))⟩
  · rw [v110NextDepth,if_neg ha] at hn
    omega

/-- A nonterminal next anchor before the horizon is selected by strict
coefficient movement, not merely by arbitrary partition refinement. -/
theorem v110_next_motion (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω)
    (hd : d < L) (ht : ¬ terminal d (cell d x))
    (hn : v110NextDepth cell coeff terminal b L d x < L)
    (hnot : ¬ terminal (v110NextDepth cell coeff terminal b L d x)
      (cell (v110NextDepth cell coeff terminal b L d x) x)) :
    b < ‖coeff (v110NextDepth cell coeff terminal b L d x)
        (cell (v110NextDepth cell coeff terminal b L d x) x)-coeff d (cell d x)‖ := by
  let shifted : ℕ → Ω → C := fun k y => cell (d+1+k) y
  let stop : ℕ → C → Prop := fun k c => terminal (d+1+k) c ∨
    b < ‖coeff (d+1+k) c-coeff d (cell d x)‖
  let k := v21FirstStop shifted stop (L-(d+1)) x
  have hnext : v110NextDepth cell coeff terminal b L d x = d+1+k := by
    simp [v110NextDepth,hd,ht,k,shifted,stop]
  have hlt : k < L-(d+1) := by rw [hnext] at hn; omega
  have he := v21_first_stop_eligible shifted stop (L-(d+1)) x
  change (k ≤ L-(d+1) ∧ (terminal (d+1+k) (cell (d+1+k) x) ∨
    b < ‖coeff (d+1+k) (cell (d+1+k) x)-coeff d (cell d x)‖)) ∨ k = L-(d+1) at he
  rw [hnext] at hnot ⊢
  rcases he with ⟨_,h | h⟩ | h
  · exact (hnot h).elim
  · exact h
  · exact (ne_of_lt hlt h).elim

end V110Stages

section V110ProjectionStages
variable {Ω C X H I : Type*} [MeasurableSpace Ω] [Fintype C] [DecidableEq C]
    [NormedAddCommGroup X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype I] [DecidableEq I]

/-- The measurable finite stage atoms admit a genuine parent map. Empty
labels are allowed but have no effect on the resulting L² spaces. -/
noncomputable def v110AtomParent {A : Type*} (label : ℕ → Ω → A) (k : ℕ) (a : A) : A :=
  if h : ∃ x, label (k+1) x = a then label k (Classical.choose h) else a

theorem v110_parent_contains {A : Type*} (label : ℕ → Ω → A)
    (href : ∀ k x y, label (k+1) y = label (k+1) x → label k y = label k x)
    (k : ℕ) (a : A) : {x | label (k+1) x = a} ⊆ {x | label k x = v110AtomParent label k a} := by
  intro x hx
  have h : ∃ y, label (k+1) y = a := ⟨x,hx⟩
  change label k x = v110AtomParent label k a
  rw [v110AtomParent,dif_pos h]
  exact href k (Classical.choose h) x (hx.trans (Classical.choose_spec h).symm)

/-- Explicit stage columns, with a harmless full mask on empty atoms so
inheritance holds on the entire finite index type. -/
noncomputable def v110StageMask {L : ℕ} (label : ℕ → Ω → Fin (L+1) × C)
    (mask : ℕ → ℕ → C → Finset I) (k layer : ℕ) (a : Fin (L+1) × C) : Finset I :=
  if ∃ x, label k x = a then mask a.1.val layer a.2 else Finset.univ

/-- The constructed first-motion partitions and the original inherited
physical masks yield the one-step refinement identity for the actual
L² stage columns. There is no additional stage-span inclusion premise. -/
theorem v110_stage_column_refinement (μ : Measure Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hm : ∀ k c, MeasurableSet {x | cell k x = c})
    (mask : ℕ → ℕ → C → Finset I) (Φ : I → Ω → H)
    (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x)) :
    let label := v110StageLabel cell coeff terminal b L s hs
    let A : ℕ → (Fin (L+1) × C) → Set Ω := fun k a => {x | label k x = a}
    let columns := v54MaskedColumns A (v110StageMask label mask) Φ
    (∀ k layer a i, MemLp (columns k layer a i) 2 μ) ∧ V50OneStepRefinement μ columns := by
  classical
  dsimp only
  let label := v110StageLabel cell coeff terminal b L s hs
  let A : ℕ → (Fin (L+1) × C) → Set Ω := fun k a => {x | label k x = a}
  let M := v110StageMask label mask
  let parent := v110AtomParent label
  have hrf : ∀ k x y, label (k+1) y = label (k+1) x → label k y = label k x :=
    v110_stage_refines cell coeff terminal b L s hs href
  have hpart : ∀ k x, ∃! a, x ∈ A k a := by
    intro k x; exact ⟨label k x,rfl,fun a ha => ha.symm⟩
  have hp : ∀ k a, A (k+1) a ⊆ A k (parent k a) := v110_parent_contains label hrf
  have hmeas (k : ℕ) (a : Fin (L+1) × C) : MeasurableSet (A k a) := by
    by_cases h : ∃ x, label k x = a
    · obtain ⟨x,hx⟩ := h
      have he : A k a = {y | cell (v110StageDepth cell coeff terminal b L s x k) y =
          cell (v110StageDepth cell coeff terminal b L s x k) x} := by
        ext y
        change label k y = a ↔ _
        rw [← hx]
        exact v110_stage_fiber cell coeff terminal b L s hs href k x y
      rw [he]; exact hm _ _
    · have he : A k a = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx; exact h ⟨x,hx⟩
      rw [he]; exact MeasurableSet.empty
  have hmask (k layer : ℕ) (a : Fin (L+1) × C) : M k layer (parent k a) ⊆ M (k+1) layer a := by
    by_cases he : ∃ x, label (k+1) x = a
    · obtain ⟨x,hx⟩ := he
      have hp' : label k x = parent k a := hp k a hx
      have hnon : ∃ y, label k y = parent k a := ⟨x,hp'⟩
      dsimp [M,v110StageMask]
      rw [if_pos hnon,if_pos ⟨x,hx⟩,← hp',← hx]
      exact hinherit _ _ (v110_stage_ge cell coeff terminal b L s x k) layer x
    · dsimp [M,v110StageMask]
      rw [if_neg he]
      exact Finset.subset_univ _
  constructor
  · intro k layer a i
    unfold v54MaskedColumns
    split_ifs
    · exact (hΦ i).indicator (hmeas k a)
    · exact MemLp.zero
  · exact v54_masked_column_refinement μ A M Φ parent hpart hp hmask

end V110ProjectionStages
end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- Apply Lemma 3.3 to the stage spaces constructed from the first-motion
rule, simultaneously obtaining the anchor-row and square-variation
estimates. The coefficient field and terminal predicate must still be
identified with the actual attempt in Lemma 3.4. -/
theorem v110_stage_lemma33 {Ω C X H I Row : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] [NormedAddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I] [DecidableEq I]
    [Fintype Row] {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    [∀ r, NormedSpace ℂ (Y r)] {T : ℕ}
    (μ : Measure Ω) (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hm : ∀ k c, MeasurableSet {x | cell k x = c})
    (mask : ℕ → ℕ → C → Finset I) (Φ : I → Ω → H)
    (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x))
    (m : ℕ) (N : Row → Fin (T+1)) (B : (r : Row) → Lp H 2 μ →L[ℂ] Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2) (x : Lp H 2 μ) :
    let label := v110StageLabel cell coeff terminal b L s hs
    let A : ℕ → (Fin (L+1) × C) → Set Ω := fun k a => {y | label k y = a}
    let columns := v54MaskedColumns A (v110StageMask label mask) Φ
    ∃ hc : ∀ k layer a i, MemLp (columns k layer a i) 2 μ,
      V43Lemma33Goal m (v50AnchorStageFamily μ columns hc) N B x := by
  dsimp only
  obtain ⟨hc,hr⟩ := v110_stage_column_refinement μ cell coeff terminal b L s hs
    href hm mask Φ hΦ hinherit
  exact ⟨hc,v50_anchor_stage_lemma33 μ _ hc hr N B hrow x⟩

end OpenAI086

/-! V110.1. Actual last-layer coefficients and their local/stage identities.
The coefficient field is a Euclidean vector, not the sup norm on Fin n → ℂ.
The local projections live in the original ambient Bochner L². Unselected
labels are explicitly zeroed, including on empty cells. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
section V1101Local
variable {Ω H I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype I] [DecidableEq I]

noncomputable def v1101Masked (A : Set Ω) (M : Finset I) (Φ : I → Ω → H)
    (i : I) : Ω → H := if i ∈ M then A.indicator (Φ i) else 0

theorem v1101_masked_memLp (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ) (i : I) :
    MemLp (v1101Masked A M Φ i) 2 μ := by
  unfold v1101Masked
  split_ifs
  · exact (hΦ i).indicator hA
  · exact MemLp.zero

noncomputable def v1101LocalColumns (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : ℕ → Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (k : ℕ) : I → Lp H 2 μ :=
  v44L2Columns μ (v1101Masked A (M k) Φ)
    (v1101_masked_memLp μ A hA (M k) Φ hΦ)

/-- Ordered local product: no commutation of different layers is used. -/
noncomputable def v1101LocalProduct {μ : Measure Ω} (F : ℕ → I → Lp H 2 μ)
    (g : Lp H 2 μ) : ℕ → Lp H 2 μ
  | 0 => g
  | k+1 => v44Projection (F k) (v1101LocalProduct F g k)

theorem v1101_local_repr (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (g : Lp H 2 μ) :
    ∃ c : I → ℂ, (∀ i ∉ M, c i = 0) ∧
      ∀ᵐ x ∂μ, x ∈ A →
        v44Projection (v1101LocalColumns μ A hA (fun _ => M) Φ hΦ 0) g x =
          ∑ i, c i • Φ i x := by
  classical
  let F := v1101LocalColumns μ A hA (fun _ => M) Φ hΦ 0
  obtain ⟨d, hd⟩ := v44_projection_repr F g
  let c : I → ℂ := fun i => if i ∈ M then d i else 0
  refine ⟨c, fun i hi => if_neg hi, ?_⟩
  have he := v44_l2_sum_ae μ (v1101Masked A M Φ)
    (v1101_masked_memLp μ A hA M Φ hΦ) d
  change (fun x => (∑ i, d i • F i) x) =ᵐ[μ] _ at he
  rw [hd] at he
  filter_upwards [he] with x hx hmem
  rw [hx]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ M <;> simp [v1101Masked,c,hi,Set.indicator_of_mem hmem]

/-- The chosen coefficients of the last projection are zero-padded over
all labels. In particular there is no dependence on the number of labels
born off this cell. -/
noncomputable def v1101LocalCoeff (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : ℕ → Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (g : Lp H 2 μ) (k : ℕ) : I → ℂ :=
  Classical.choose (v1101_local_repr μ A hA (M k) Φ hΦ
    (v1101LocalProduct (v1101LocalColumns μ A hA M Φ hΦ) g k))

theorem v1101_local_coeff_spec (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : ℕ → Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (g : Lp H 2 μ) (k : ℕ) :
    (∀ i ∉ M k, v1101LocalCoeff μ A hA M Φ hΦ g k i = 0) ∧
      (∀ᵐ x ∂μ, x ∈ A →
        v1101LocalProduct (v1101LocalColumns μ A hA M Φ hΦ) g (k+1) x =
          ∑ i, v1101LocalCoeff μ A hA M Φ hΦ g k i • Φ i x) := by
  exact Classical.choose_spec (v1101_local_repr μ A hA (M k) Φ hΦ
    (v1101LocalProduct (v1101LocalColumns μ A hA M Φ hΦ) g k))

/-- Equality on an atom suffices for equality of the local refits. -/
theorem v1101_local_refit_congr (μ : Measure Ω) (A : Set Ω)
    (F : I → Ω → H) (hF : ∀ i, MemLp (F i) 2 μ)
    (hs : ∀ i x, x ∉ A → F i x = 0) (z w : Lp H 2 μ)
    (he : ∀ᵐ x ∂μ, x ∈ A → z x = w x) :
    v44Projection (v44L2Columns μ F hF) z =
      v44Projection (v44L2Columns μ F hF) w := by
  apply v45_refit_eq_of_moments
  intro i
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,MemLp.coeFn_toLp (hF i)] with x hx hf
  change inner ℂ (z x) (((hF i).toLp (F i)) x) =
    inner ℂ (w x) (((hF i).toLp (F i)) x)
  rw [hf]
  by_cases h : x ∈ A
  · rw [hx h]
  · simp [hs i x h]

end V1101Local

/-- On a positive-measure cell the private coordinates uniquely determine
all the coefficients of the product. This is uniqueness in L², not a
pointwise assumption about chosen representatives. -/
theorem v1101_private_coeff_unique {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Set Ω) (hmass : μ A ≠ 0)
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ) (hε : ∀ i, ε i ≠ 0)
    (c d : Fin n → ℂ)
    (he : ∀ᵐ x ∂μ, x ∈ A →
      (∑ i, c i • v44PrivateColumn φ ε i x) = ∑ i, d i • v44PrivateColumn φ ε i x) : c = d := by
  by_contra hn
  have hzero : ∀ᵐ x ∂μ, x ∉ A := by
    filter_upwards [he] with x hx hmem
    exact hn (v44_private_pointwise_injective φ ε hε x (hx hmem))
  rw [ae_iff] at hzero
  exact hmass (by simpa using hzero)

section V1101Stage
variable {Ω H I Atom : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype I] [DecidableEq I] [Fintype Atom] [DecidableEq Atom]

/-- Exact evaluation of one global stage projection on each atom. -/
theorem v1101_stage_projection_ae (μ : Measure Ω) (label : Ω → Atom)
    (F : Atom → I → Ω → H) (hF : ∀ a i, MemLp (F a i) 2 μ)
    (hs : ∀ a i x, label x ≠ a → F a i x = 0) (g : Lp H 2 μ) :
    ∀ᵐ x ∂μ,
      v44Projection (v44L2Columns μ (fun p : Atom × I => F p.1 p.2)
        (fun p => hF p.1 p.2)) g x =
      v44Projection (v44L2Columns μ (F (label x)) (hF (label x))) g x := by
  let A : Atom → Set Ω := fun a => {x | label x = a}
  have hd : ∀ a b, a ≠ b → Disjoint (A a) (A b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hx hy
    exact hab (hx.symm.trans hy)
  rw [v54_global_projection_eq_local_sum μ A F hF hd hs g]
  exact v1091_level_patch μ label (fun a => v44Projection (v45CutColumns μ F hF a) g)
    (fun a => v45_cut_refit_support μ A F hF hs g a)

/-- Layer-by-layer locality of the genuine ordered stage product. The
same atom is used in every layer, even though projections need not commute. -/
theorem v1101_stage_product_ae (μ : Measure Ω) (label : Ω → Atom)
    (F : ℕ → Atom → I → Ω → H) (hF : ∀ k a i, MemLp (F k a i) 2 μ)
    (hs : ∀ k a i x, label x ≠ a → F k a i x = 0)
    (g : Lp H 2 μ) (m : ℕ) :
    ∀ᵐ x ∂μ,
      v1101LocalProduct (fun k => v44L2Columns μ
        (fun p : Atom × I => F k p.1 p.2) (fun p => hF k p.1 p.2)) g m x =
      v1101LocalProduct (fun k => v44L2Columns μ (F k (label x)) (hF k (label x))) g m x := by
  induction m with
  | zero => exact Filter.Eventually.of_forall (fun x => rfl)
  | succ k ih =>
    let G := v1101LocalProduct (fun j => v44L2Columns μ
      (fun p : Atom × I => F j p.1 p.2) (fun p => hF j p.1 p.2)) g k
    let Z := fun a => v1101LocalProduct (fun j => v44L2Columns μ (F j a) (hF j a)) g k
    have he (a : Atom) : v44Projection (v44L2Columns μ (F k a) (hF k a)) G =
        v44Projection (v44L2Columns μ (F k a) (hF k a)) (Z a) := by
      apply v1101_local_refit_congr μ {x | label x = a} (F k a) (hF k a) (hs k a)
      filter_upwards [ih] with x hx hmem
      change label x = a at hmem
      simpa only [G,Z,hmem] using hx
    filter_upwards [v1101_stage_projection_ae μ label (F k) (hF k) (hs k) G] with x hx
    change v44Projection (v44L2Columns μ (fun p : Atom × I => F k p.1 p.2)
      (fun p => hF k p.1 p.2)) G x =
      v44Projection (v44L2Columns μ (F k (label x)) (hF k (label x))) (Z (label x)) x
    rw [hx,he]

end V1101Stage

/-- Identify the existing Lemma 3.3 ordered product with the explicit
local-product recursion used above. -/
theorem v1101_ordered_product_eq {Ω H Atom I : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Atom] [Fintype I]
    [DecidableEq Atom] [DecidableEq I] {T : ℕ} (μ : Measure Ω)
    (F : V50ColumnFamily (Ω := Ω) (H := H) (Atom := Atom) (Label := I))
    (hF : ∀ k j a i, MemLp (F k j a i) 2 μ)
    (t : Fin (T+1)) (m : ℕ) (g : Lp H 2 μ) :
    v50AnchorOrderedProduct μ F hF t m g =
      v1101LocalProduct (v50AnchorStageColumns μ F hF t.val) g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change v44Projection (v50AnchorStageColumns μ F hF t.val k)
      (v50AnchorOrderedProduct μ F hF t k g) = _
    rw [ih] <;> rfl

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
section V1101Actual
variable {Ω C : Type*} [MeasurableSpace Ω] [Fintype C] [DecidableEq C] {n : ℕ}

/-- The actual coefficient field driving the V110 anchor rule. The
Euclidean norm is essential: the norm of an unwrapped function type
would instead be the maximum coordinate magnitude. -/
noncomputable def v1101ActualCoeff (μ : Measure Ω) (cell : ℕ → Ω → C)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (g : Lp (V44Value n) 2 μ) (k d : ℕ) (c : C) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (v1101LocalCoeff μ {x | cell d x = c} (hm d c)
    (fun j => mask d j c) (v44PrivateColumn φ ε) hΦ g k)

/-- The physical local product associated with a stage atom is the same
product that defines its actual coefficient field. All equalities hold
in the common ambient L², independently of normalization of each cell. -/
theorem v1101_stage_actual_synthesis (μ : Measure Ω) (cell : ℕ → Ω → C)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (g : Lp (V44Value n) 2 μ) (k : ℕ)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x)) :
    let coeff := v1101ActualCoeff μ cell hm mask φ ε hΦ g k
    let label := v110StageLabel cell coeff terminal b L s hs
    let A : ℕ → (Fin (L+1) × C) → Set Ω := fun t a => {x | label t x = a}
    let F := v54MaskedColumns A (v110StageMask label mask) (v44PrivateColumn φ ε)
    ∃ hc : ∀ t j a i, MemLp (F t j a i) 2 μ,
      V50OneStepRefinement μ F ∧
      ∀ t : ℕ, ∀ᵐ x ∂μ,
        v1101LocalProduct (v50AnchorStageColumns μ F hc t) g (k+1) x =
          ∑ i, (coeff (label t x).1.val (label t x).2).ofLp i • v44PrivateColumn φ ε i x := by
  classical
  dsimp only
  let coeff := v1101ActualCoeff μ cell hm mask φ ε hΦ g k
  let label := v110StageLabel cell coeff terminal b L s hs
  let A : ℕ → (Fin (L+1) × C) → Set Ω := fun t a => {x | label t x = a}
  let F := v54MaskedColumns A (v110StageMask label mask) (v44PrivateColumn φ ε)
  obtain ⟨hc,hr⟩ := v110_stage_column_refinement μ cell coeff terminal b L s hs href hm
    mask (v44PrivateColumn φ ε) hΦ hinherit
  refine ⟨hc,hr,?_⟩
  intro t
  have hsupport : ∀ j a i x, label t x ≠ a → F t j a i x = 0 := by
    intro j a i x hx
    simp [F,v54MaskedColumns,A,Set.indicator_of_notMem (show x ∉ A t a from hx)]
  have he := v1101_stage_product_ae μ (label t) (F t) (hc t) hsupport g (k+1)
  have hlocal (a : Fin (L+1) × C) : (∀ᵐ x ∂μ, label t x = a →
      v1101LocalProduct (fun j => v44L2Columns μ (F t j a) (hc t j a)) g (k+1) x =
        ∑ i, (coeff a.1.val a.2).ofLp i • v44PrivateColumn φ ε i x) := by
    by_cases h : ∃ y, label t y = a
    · obtain ⟨y,hy⟩ := h
      have hA : A t a = {x | cell a.1.val x = a.2} := by
        rw [← hy]
        ext x
        exact v110_stage_fiber cell coeff terminal b L s hs href t y x
      have hcols (j : ℕ) : (v44L2Columns μ (F t j a) (hc t j a)) =
          v1101LocalColumns μ {x | cell a.1.val x = a.2} (hm _ _)
            (fun j => mask a.1.val j a.2) (v44PrivateColumn φ ε) hΦ j := by
        have hf : F t j a = v1101Masked {x | cell a.1.val x = a.2}
            (mask a.1.val j a.2) (v44PrivateColumn φ ε) := by
          have hex : ∃ y, label t y = a := ⟨y,hy⟩
          funext i
          simp [F,v54MaskedColumns,v110StageMask,hex,hA,v1101Masked]
        funext i
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hc t j a i),
          MemLp.coeFn_toLp (v1101_masked_memLp μ {x | cell a.1.val x = a.2}
            (hm _ _) (mask a.1.val j a.2) (v44PrivateColumn φ ε) hΦ i)] with x hx hy'
        change ((hc t j a i).toLp (F t j a i)) x =
          ((v1101_masked_memLp μ {x | cell a.1.val x = a.2}
            (hm _ _) (mask a.1.val j a.2) (v44PrivateColumn φ ε) hΦ i).toLp _) x
        rw [hx,hy',hf]
      have hfun : (fun j => v44L2Columns μ (F t j a) (hc t j a)) =
          v1101LocalColumns μ {x | cell a.1.val x = a.2} (hm _ _)
            (fun j => mask a.1.val j a.2) (v44PrivateColumn φ ε) hΦ := funext hcols
      rw [hfun]
      have hh := (v1101_local_coeff_spec μ {x | cell a.1.val x = a.2} (hm _ _)
        (fun j => mask a.1.val j a.2) (v44PrivateColumn φ ε) hΦ g k).2
      filter_upwards [hh] with x hx hmem
      have hcell : x ∈ {x | cell a.1.val x = a.2} := by
        rw [← hA]; exact hmem
      exact hx hcell
    · exact Filter.Eventually.of_forall (fun x hx => (h ⟨x,hx⟩).elim)
  filter_upwards [he,ae_all_iff.mpr hlocal] with x hx hh
  exact hx.trans (hh (label t x) rfl)

end V1101Actual

section V1101Restart
variable {Ω C X : Type*} [NormedAddCommGroup X]

/-- A terminal cut (or horizon) is absorbing for all later stages. -/
theorem v1101_inactive_next (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L d : ℕ) (x : Ω)
    (h : ¬ (d < L ∧ ¬ terminal d (cell d x))) :
    v110NextDepth cell coeff terminal b L d x = d := by
  simp [v110NextDepth,h]

/-- If stage T is an active anchor, all previous stages were active.
In particular a terminal cut is never charged as a coefficient motion. -/
theorem v1101_active_prior (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω) (T j : ℕ) (hj : j ≤ T)
    (hT : v110StageDepth cell coeff terminal b L s x T < L ∧
      ¬ terminal (v110StageDepth cell coeff terminal b L s x T)
        (cell (v110StageDepth cell coeff terminal b L s x T) x)) :
    v110StageDepth cell coeff terminal b L s x j < L ∧
      ¬ terminal (v110StageDepth cell coeff terminal b L s x j)
        (cell (v110StageDepth cell coeff terminal b L s x j) x) := by
  induction T generalizing j with
  | zero =>
    have he : j = 0 := by omega
    simpa [he] using hT
  | succ T ih =>
    by_cases he : j = T+1
    · simpa [he] using hT
    · have hp : v110StageDepth cell coeff terminal b L s x T < L ∧
          ¬ terminal (v110StageDepth cell coeff terminal b L s x T)
            (cell (v110StageDepth cell coeff terminal b L s x T) x) := by
        by_contra hn
        have hstep := v1101_inactive_next cell coeff terminal b L
          (v110StageDepth cell coeff terminal b L s x T) x hn
        exact hn (by simpa only [v110StageDepth,hstep] using hT)
      exact ih j (by omega) hp

/-- Actual restart paths incur T strict motions, not T minus the
number of terminal cuts. -/
theorem v1101_restart_all_motion (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω) (T : ℕ)
    (hT : v110StageDepth cell coeff terminal b L s x T < L ∧
      ¬ terminal (v110StageDepth cell coeff terminal b L s x T)
        (cell (v110StageDepth cell coeff terminal b L s x T) x)) (j : Fin T) :
    b < ‖coeff (v110StageDepth cell coeff terminal b L s x (j.val+1))
        (cell (v110StageDepth cell coeff terminal b L s x (j.val+1)) x) -
      coeff (v110StageDepth cell coeff terminal b L s x j.val)
        (cell (v110StageDepth cell coeff terminal b L s x j.val) x)‖ := by
  have hjlt := j.isLt
  have hj := v1101_active_prior cell coeff terminal b L s x T j.val (by omega) hT
  have hj1 := v1101_active_prior cell coeff terminal b L s x T (j.val+1) (by omega) hT
  exact v110_next_motion cell coeff terminal b L
    (v110StageDepth cell coeff terminal b L s x j.val) x hj.1 hj.2 hj1.1 hj1.2

end V1101Restart
end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
section V1101Union
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω C X : Type*} [MeasurableSpace Ω] [Fintype C] [DecidableEq C]
  [NormedAddCommGroup X]

/-- A restart union consists only of active stage-T atoms of the
attempt. Intersecting with the attempt root excludes other branches. -/
noncomputable def v1101RestartUnion (R : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T : ℕ) : Set Ω :=
  {x | x ∈ R ∧ v110StageDepth cell coeff terminal b L s x T < L ∧
    ¬ terminal (v110StageDepth cell coeff terminal b L s x T)
      (cell (v110StageDepth cell coeff terminal b L s x T) x)}

theorem v1101_stage_fiber_measurable (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (T : ℕ) (a : Fin (L+1) × C) :
    MeasurableSet {x | v110StageLabel cell coeff terminal b L s hs T x = a} := by
  classical
  by_cases h : ∃ y, v110StageLabel cell coeff terminal b L s hs T y = a
  · obtain ⟨y,hy⟩ := h
    rw [← hy]
    have he : {x | v110StageLabel cell coeff terminal b L s hs T x =
      v110StageLabel cell coeff terminal b L s hs T y} =
      {x | cell (v110StageDepth cell coeff terminal b L s y T) x =
        cell (v110StageDepth cell coeff terminal b L s y T) y} := by
      ext x
      exact v110_stage_fiber cell coeff terminal b L s hs href T y x
    rw [he]
    exact hm _ _
  · have he : {x | v110StageLabel cell coeff terminal b L s hs T x = a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h ⟨x,hx⟩
    rw [he]; exact MeasurableSet.empty

/-- The restart union is a finite union of disjoint stage atoms. -/
theorem v1101_restart_union_eq (R : Set Ω) (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T : ℕ) (hs : s ≤ L) :
    v1101RestartUnion R cell coeff terminal b L s T =
      R ∩ ⋃ a : Fin (L+1) × C,
        if a.1.val < L ∧ ¬ terminal a.1.val a.2 then
          {x | v110StageLabel cell coeff terminal b L s hs T x = a} else ∅ := by
  classical
  ext x
  constructor
  · rintro ⟨hx,hd,ht⟩
    refine ⟨hx,Set.mem_iUnion.mpr ⟨v110StageLabel cell coeff terminal b L s hs T x,?_⟩⟩
    have hh : (v110StageLabel cell coeff terminal b L s hs T x).1.val < L ∧
        ¬ terminal (v110StageLabel cell coeff terminal b L s hs T x).1.val
          (v110StageLabel cell coeff terminal b L s hs T x).2 := ⟨hd,ht⟩
    rw [if_pos hh]; rfl
  · rintro ⟨hx,hu⟩
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hu
    by_cases h : a.1.val < L ∧ ¬ terminal a.1.val a.2
    · rw [if_pos h] at ha
      change v110StageLabel cell coeff terminal b L s hs T x = a at ha
      rw [← ha] at h
      exact ⟨hx,h.1,h.2⟩
    · simp [h] at ha

theorem v1101_restart_union_measurable (R : Set Ω) (hR : MeasurableSet R)
    (cell : ℕ → Ω → C) (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T : ℕ) (hs : s ≤ L)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c}) :
    MeasurableSet (v1101RestartUnion R cell coeff terminal b L s T) := by
  classical
  rw [v1101_restart_union_eq R cell coeff terminal b L s T hs]
  apply hR.inter
  apply MeasurableSet.iUnion
  intro a
  split_ifs
  · exact v1101_stage_fiber_measurable cell coeff terminal b L s hs href hm T a
  · exact MeasurableSet.empty

end V1101Union

/-- A single actual restart budget. No hypothesis of coefficient motion
or of stage-increment synthesis is passed to this theorem: both are
obtained from the actual refits and the first-motion construction.
The input to the attempt is the root restriction of its representative. -/
theorem v1101_actual_restart_budget {Ω C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (cell : ℕ → Ω → C) (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (g : Lp (V44Value n) 2 μ) (k : ℕ) (terminal : ℕ → C → Prop)
    (D a τ : ℝ) (hD : 0 < D) (ha : 0 < a) (hτ : 0 < τ)
    (hε : ∀ i, 1/D ≤ ε i) (hcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a)
    (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x)) :
    let z := v23RestrictL2 μ R hR g
    let coeff := v1101ActualCoeff μ cell hm mask φ ε hΦ z k
    let S := v1101RestartUnion R cell coeff terminal (τ*a) L s T
    let E := ((k+1:ℕ):ℝ)^2*(v20PaperL T)^(2*k)*(4*D^5)^2/((T:ℝ)*(D⁻¹*τ)^2)
    ∃ hS : MeasurableSet S, (μ S).toReal ≤ E*(μ R).toReal ∧
      ‖v23RestrictL2 μ S hS g‖^2 ≤ E*‖z‖^2 := by
  classical
  dsimp only
  let z := v23RestrictL2 μ R hR g
  let coeff := v1101ActualCoeff μ cell hm mask φ ε hΦ z k
  let b := τ*a
  let S := v1101RestartUnion R cell coeff terminal b L s T
  let label := v110StageLabel cell coeff terminal b L s hs
  let A : ℕ → (Fin (L+1) × C) → Set Ω := fun t q => {x | label t x = q}
  let F := v54MaskedColumns A (v110StageMask label mask) (v44PrivateColumn φ ε)
  have hS : MeasurableSet S := v1101_restart_union_measurable R hR cell coeff terminal b L s T hs href hm
  obtain ⟨hc,hr,hsyn⟩ := v1101_stage_actual_synthesis μ cell hm mask φ ε hΦ z k terminal b L s hs href hinherit
  let P : Fin (T+1) → Lp (V44Value n) 2 μ := fun t => v50AnchorOrderedProduct μ F hc t (k+1) z
  let δ : Fin T → Lp (V44Value n) 2 μ := fun j => P j.succ - P j.castSucc
  let c : Fin T → Ω → Fin n → ℂ := fun j x => (coeff (label (j.val+1) x).1.val (label (j.val+1) x).2).ofLp
  let d : Fin T → Ω → Fin n → ℂ := fun j x => (coeff (label j.val x).1.val (label j.val x).2).ofLp
  have hsynP (t : Fin (T+1)) : ∀ᵐ x ∂μ, P t x =
      ∑ i, (coeff (label t.val x).1.val (label t.val x).2).ofLp i • v44PrivateColumn φ ε i x := by
    dsimp only [P]
    rw [v1101_ordered_product_eq]
    exact hsyn t.val
  have hδ (j : Fin T) : ∀ᵐ x ∂μ, x ∈ S → δ j x =
      (∑ i, c j x i • v44PrivateColumn φ ε i x) -
        (∑ i, d j x i • v44PrivateColumn φ ε i x) := by
    filter_upwards [Lp.coeFn_sub (P j.succ) (P j.castSucc),hsynP j.succ,hsynP j.castSucc] with x hx hy hz _
    change (P j.succ - P j.castSucc) x = _
    rw [hx,hy,hz] <;> rfl
  have hmove (j : Fin T) : ∀ᵐ x ∂μ, x ∈ S → τ*a ≤ v42L2Norm (c j x-d j x) := by
    apply Filter.Eventually.of_forall
    intro x hx
    have h := v1101_restart_all_motion cell coeff terminal b L s x T hx.2 j
    have hnorm : ‖coeff (label (j.val+1) x).1.val (label (j.val+1) x).2 -
        coeff (label j.val x).1.val (label j.val x).2‖ = v42L2Norm (c j x-d j x) := by
      simp [EuclideanSpace.norm_eq,v42L2Norm,c,d]
    change b < ‖coeff (label (j.val+1) x).1.val (label (j.val+1) x).2 -
        coeff (label j.val x).1.val (label j.val x).2‖ at h
    rw [hnorm] at h
    exact h.le
  have hv : (∑ j, ‖δ j‖^2) ≤ ((k+1:ℕ):ℝ)^2*(v20PaperL T)^(2*k)*‖z‖^2 := by
    have h := v22_submodule_variation (𝕜 := ℂ) (T := T) (k+1)
      (v50AnchorStageFamily μ F hc)
      (v50_anchor_stage_family_nested μ F hc hr) z
    simpa only [δ,P,v50AnchorOrderedProduct,Nat.add_sub_cancel] using h
  refine ⟨hS,?_⟩
  exact v110_restart_budgets μ R S hR hS T hT g δ φ ε c d D a τ
    (((k+1:ℕ):ℝ)^2*(v20PaperL T)^(2*k)) hD ha hτ (by positivity) hε hcap hmove hδ hv

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- Local ordered products agree on a cell when the input agrees there.
This lets an attempt use the same representative as its parent. -/
theorem v1101_local_product_congr {Ω H I : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I] [DecidableEq I]
    (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : ℕ → Finset I) (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (z w : Lp H 2 μ) (he : ∀ᵐ x ∂μ, x ∈ A → z x = w x) (m : ℕ) :
    ∀ᵐ x ∂μ, x ∈ A →
      v1101LocalProduct (v1101LocalColumns μ A hA M Φ hΦ) z m x =
        v1101LocalProduct (v1101LocalColumns μ A hA M Φ hΦ) w m x := by
  induction m with
  | zero => exact he
  | succ k ih =>
    let F := v1101LocalColumns μ A hA M Φ hΦ
    have hz : v44Projection (F k) (v1101LocalProduct F z k) =
        v44Projection (F k) (v1101LocalProduct F w k) := by
      apply v1101_local_refit_congr μ A (v1101Masked A (M k) Φ)
        (v1101_masked_memLp μ A hA (M k) Φ hΦ)
      · intro i x hx
        by_cases hi : i ∈ M k <;> simp [v1101Masked,hi,Set.indicator_of_notMem hx]
      · exact ih
    exact Filter.Eventually.of_forall (fun x _ => congrArg (fun u : Lp H 2 μ => u x) hz)

/-- On a positive-mass subcell of a restart root, actual coefficients
computed using the restricted representative are exactly the original
coefficients. No global label-count premise is involved. -/
theorem v1101_coeff_root_invariant {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A R : Set Ω) (hA : MeasurableSet A) (hR : MeasurableSet R)
    (hsub : A ⊆ R) (hmass : μ A ≠ 0) (M : ℕ → Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ) (hε : ∀ i, ε i ≠ 0)
    (hΦ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ) (g : Lp (V44Value n) 2 μ) (k : ℕ) :
    v1101LocalCoeff μ A hA M (v44PrivateColumn φ ε) hΦ (v23RestrictL2 μ R hR g) k =
      v1101LocalCoeff μ A hA M (v44PrivateColumn φ ε) hΦ g k := by
  let z := v23RestrictL2 μ R hR g
  have he : ∀ᵐ x ∂μ, x ∈ A → z x = g x := by
    filter_upwards [v23_restrict_ae μ R hR g] with x hx hmem
    rw [show z x = R.indicator (fun y => g y) x from hx,Set.indicator_of_mem (hsub hmem)]
  have hp := v1101_local_product_congr μ A hA M (v44PrivateColumn φ ε) hΦ z g he (k+1)
  have hz := (v1101_local_coeff_spec μ A hA M (v44PrivateColumn φ ε) hΦ z k).2
  have hg := (v1101_local_coeff_spec μ A hA M (v44PrivateColumn φ ε) hΦ g k).2
  apply v1101_private_coeff_unique μ A hmass φ ε hε
  filter_upwards [hp,hz,hg] with x h1 h2 h3 hx
  exact (h2 hx).symm.trans ((h1 hx).trans (h3 hx))

/-- Apply the existing numerical cutoff to the sharper actual variation
factor. The logarithmic envelope hypothesis is kept explicit. -/
theorem v1101_restart_factor_half (D L : ℝ) (m T : ℕ)
    (hD : 2 ≤ D) (hm : 1 ≤ m) (hT : 0 < T) (hL : 1 ≤ L)
    (hLbound : L ≤ (2*D*((m:ℝ)+1))^4)
    (hcut : (2*D*((m:ℝ)+1))^(v48RestartExponent m) ≤ (T:ℝ)) :
    (m:ℝ)^2*L^(2*(m-1))*(4*D^5)^2/((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) < 1/2 := by
  have hEq : (m:ℝ)^2*L^(2*(m-1))*(4*D^5)^2/((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) =
      16*D^32*(m:ℝ)^2*L^(2*(m-1))/(T:ℝ) := by
    calc
      _ = (m:ℝ)^2*L^(2*(m-1))*16*D^10/((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) := by ring
      _ = _ := v48_restart_factor_from_variation D L m T (by linarith) hT
  rw [hEq]
  have hp : L^(2*(m-1)) ≤ L^(2*m) := pow_le_pow_right₀ hL (by omega)
  have hTp : 0 < (T:ℝ) := by exact_mod_cast hT
  have hle : 16*D^32*(m:ℝ)^2*L^(2*(m-1))/(T:ℝ) ≤ v48RestartFactor D L m T := by
    unfold v48RestartFactor
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hTp.le
  exact lt_of_le_of_lt hle (v48_restart_factor_lt_half D L (2*D*((m:ℝ)+1)) m T
    hD hm rfl (by linarith) hLbound hcut)

section V1101AttemptPath
variable {Ω C X : Type*} [NormedAddCommGroup X]
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A successful block of T active motions advances at least T physical
depths. This is the bound required to make recursive restarts finite. -/
theorem v1101_active_growth (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω) (T : ℕ)
    (hT : v110StageDepth cell coeff terminal b L s x T < L ∧
      ¬ terminal (v110StageDepth cell coeff terminal b L s x T)
        (cell (v110StageDepth cell coeff terminal b L s x T) x)) :
    s+T ≤ v110StageDepth cell coeff terminal b L s x T := by
  induction T with
  | zero => simp [v110StageDepth]
  | succ T ih =>
    have hp := v1101_active_prior cell coeff terminal b L s x (T+1) T (by omega) hT
    have hl := ih hp
    have hstep : v110StageDepth cell coeff terminal b L s x T + 1 ≤
        v110StageDepth cell coeff terminal b L s x (T+1) := by
      change _ ≤ v110NextDepth cell coeff terminal b L (v110StageDepth cell coeff terminal b L s x T) x
      rw [v110NextDepth,if_pos hp]
      omega
    omega

/-- The recursive attempt path is optional: after termination there is
no extra copy of the last root. All attempts use one actual coefficient
field; root restriction invariance justifies this choice on subcells. -/
noncomputable def v1101AttemptPath (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T : ℕ) (x : Ω) : ℕ → Option ℕ
  | 0 => some s
  | j+1 => (v1101AttemptPath cell coeff terminal b L s T x j).bind (fun d =>
      let e := v110StageDepth cell coeff terminal b L d x T
      if e < L ∧ ¬ terminal e (cell e x) then some e else none)

theorem v1101_attempt_path_depth (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T : ℕ) (hs : s ≤ L) (x : Ω) (j d : ℕ)
    (hd : v1101AttemptPath cell coeff terminal b L s T x j = some d) :
    s+j*T ≤ d ∧ d ≤ L := by
  induction j generalizing d with
  | zero =>
    have h : s = d := by simpa [v1101AttemptPath] using hd
    subst d
    simp [hs]
  | succ j ih =>
    cases hprev : v1101AttemptPath cell coeff terminal b L s T x j with
    | none => simp [v1101AttemptPath,hprev] at hd
    | some u =>
      have hu := ih u hprev
      let e := v110StageDepth cell coeff terminal b L u x T
      by_cases hactive : e < L ∧ ¬ terminal e (cell e x)
      · have hde : e = d := by
          rw [v1101AttemptPath,hprev] at hd
          change (if e < L ∧ ¬ terminal e (cell e x) then some e else none) = some d at hd
          rw [if_pos hactive] at hd
          exact Option.some.inj hd
        have hmove := v1101_active_growth cell coeff terminal b L u x T hactive
        constructor
        · rw [← hde, Nat.succ_mul]
          simpa only [Nat.add_assoc] using (Nat.add_le_add_right hu.1 T).trans hmove
        · rw [← hde]; exact hactive.1.le
      · rw [v1101AttemptPath,hprev] at hd
        change (if e < L ∧ ¬ terminal e (cell e x) then some e else none) = some d at hd
        rw [if_neg hactive] at hd
        contradiction

/-- Explicit finite termination; no assumed bound on the number of
attempts is used. -/
theorem v1101_attempt_path_terminates (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T) (x : Ω) :
    v1101AttemptPath cell coeff terminal b L s T x (L+1) = none := by
  cases h : v1101AttemptPath cell coeff terminal b L s T x (L+1) with
  | none => rfl
  | some d =>
    have hd := v1101_attempt_path_depth cell coeff terminal b L s T hs x (L+1) d h
    have hm : L+1 ≤ (L+1)*T := by
      calc
        L+1 = (L+1)*1 := by simp
        _ ≤ (L+1)*T := Nat.mul_le_mul_left _ (show 1 ≤ T by omega)
    omega

end V1101AttemptPath
end OpenAI086

namespace OpenAI086
open scoped BigOperators
section V1101Ownership
variable {Ω C X : Type*} [NormedAddCommGroup X]
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The recursively selected attempt roots are whole physical cells.
This uses the stage-atom theorem at each restart, not a separate assumed
coherence relation between terminal paths. -/
theorem v1101_attempt_path_cell (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T : ℕ)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (j d : ℕ) (x y : Ω)
    (hx : v1101AttemptPath cell coeff terminal b L s T x j = some d)
    (he : cell d y = cell d x) :
    v1101AttemptPath cell coeff terminal b L s T y j = some d := by
  induction j generalizing d with
  | zero => exact hx
  | succ j ih =>
    cases hp : v1101AttemptPath cell coeff terminal b L s T x j with
    | none => simp [v1101AttemptPath,hp] at hx
    | some u =>
      let e := v110StageDepth cell coeff terminal b L u x T
      rw [v1101AttemptPath,hp] at hx
      change (if e < L ∧ ¬ terminal e (cell e x) then some e else none) = some d at hx
      by_cases h : e < L ∧ ¬ terminal e (cell e x)
      · rw [if_pos h] at hx
        have hd : e = d := Option.some.inj hx
        have hu : u ≤ d := by
          have hm := v1101_active_growth cell coeff terminal b L u x T h
          change u+T ≤ e at hm
          omega
        have hy := ih u hp (href u d hu y x he)
        have hs : v110StageDepth cell coeff terminal b L u y T = e :=
          v110_stage_constant cell coeff terminal b L u href T x y (by rw [show v110StageDepth cell coeff terminal b L u x T = d from hd]; exact he)
        have ha : e < L ∧ ¬ terminal e (cell e y) := by
          have hcell : cell e y = cell e x := by rw [hd]; exact he
          rw [hcell]
          exact h
        rw [v1101AttemptPath,hy]
        change (if v110StageDepth cell coeff terminal b L u y T < L ∧
          ¬ terminal (v110StageDepth cell coeff terminal b L u y T)
            (cell (v110StageDepth cell coeff terminal b L u y T) y)
          then some (v110StageDepth cell coeff terminal b L u y T) else none) = some d
        rw [hs,if_pos ha,hd]
      · rw [if_neg h] at hx
        contradiction

/-- Eligible attempts are the actual roots at or above the row's physical
cell. A finite maximum gives a unique deepest generation on each path. -/
noncomputable def v1101EligibleAttempts (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T r : ℕ) (x : Ω) : Finset ℕ :=
  (Finset.range (L+1)).filter (fun j => ∃ d ≤ r,
    v1101AttemptPath cell coeff terminal b L s T x j = some d)

/-- Existence and maximality of the row-owner generation. Full row
packing still needs the owner theorem to be joined with the actual
segment and attempt row bounds. -/
theorem v1101_owner_generation (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T r : ℕ) (x : Ω) (hr : s ≤ r) :
    ∃ j ∈ v1101EligibleAttempts cell coeff terminal b L s T r x,
      ∀ i ∈ v1101EligibleAttempts cell coeff terminal b L s T r x, i ≤ j := by
  classical
  let E := v1101EligibleAttempts cell coeff terminal b L s T r x
  have h0 : 0 ∈ E := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega),⟨s,hr,rfl⟩⟩
  have hE : E.Nonempty := ⟨0,h0⟩
  exact ⟨E.max' hE,Finset.max'_mem E hE,fun i hi => Finset.le_max' E i hi⟩

/-- On a row cell of depth r every eligible restart is the same for all
points of the cell. The deepest-generation owner is therefore spatial,
not an arbitrary pointwise choice. -/
theorem v1101_eligible_cell_constant (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T r : ℕ) (x y : Ω)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (he : cell r y = cell r x) :
    v1101EligibleAttempts cell coeff terminal b L s T r x =
      v1101EligibleAttempts cell coeff terminal b L s T r y := by
  classical
  ext j
  simp only [v1101EligibleAttempts,Finset.mem_filter]
  constructor
  · rintro ⟨hj,d,hd,hx⟩
    exact ⟨hj,d,hd,v1101_attempt_path_cell cell coeff terminal b L s T href j d x y hx (href d r hd y x he)⟩
  · rintro ⟨hj,d,hd,hy⟩
    exact ⟨hj,d,hd,v1101_attempt_path_cell cell coeff terminal b L s T href j d y x hy (href d r hd x y he.symm)⟩

end V1101Ownership
end OpenAI086

/-! V111: packing the actual optional restart paths and assembling their
rows. All additions are uncompiled candidates. The local contraction
must refer to the same coefficient field as the path. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
section V111Packing
variable {Ω C X : Type*} [MeasurableSpace Ω] [Fintype C]
  [DecidableEq C] [NormedAddCommGroup X]
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A generation is a finite set of physical root tags, not a list of
points. A tag includes depth, so equal cell names at different depths
cannot be confused. Inactive tags have empty pieces. -/
noncomputable def v111AttemptPiece (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (a : Fin (L+1) × C) : Set Ω :=
  {x | x ∈ K ∧ v1101AttemptPath cell coeff terminal b L s T x j = some a.1.val ∧
    cell a.1.val x = a.2}

/-- Whole-cell coherence upgrades every nonempty piece to a physical
cell intersected with the initial root. -/
theorem v111_attempt_piece_eq (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (a : Fin (L+1) × C)
    (href : ∀ i k, i ≤ k → ∀ x y, cell k x = cell k y → cell i x = cell i y)
    (h : (v111AttemptPiece K cell coeff terminal b L s T j a).Nonempty) :
    v111AttemptPiece K cell coeff terminal b L s T j a = K ∩ {x | cell a.1.val x = a.2} := by
  obtain ⟨y,hy⟩ := h
  ext x
  constructor
  · intro hx; exact ⟨hx.1,hx.2.2⟩
  · intro hx
    exact ⟨hx.1,v1101_attempt_path_cell cell coeff terminal b L s T href j a.1.val y x
      hy.2.1 (hx.2.trans hy.2.2.symm),hx.2⟩

theorem v111_attempt_piece_measurable (K : Set Ω) (hK : MeasurableSet K)
    (cell : ℕ → Ω → C) (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (a : Fin (L+1) × C)
    (href : ∀ i k, i ≤ k → ∀ x y, cell k x = cell k y → cell i x = cell i y)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c}) :
    MeasurableSet (v111AttemptPiece K cell coeff terminal b L s T j a) := by
  by_cases h : (v111AttemptPiece K cell coeff terminal b L s T j a).Nonempty
  · rw [v111_attempt_piece_eq K cell coeff terminal b L s T j a href h]
    exact hK.inter (hm _ _)
  · rw [Set.not_nonempty_iff_eq_empty.mp h]; exact MeasurableSet.empty

/-- Distinct active tags in the same generation are disjoint. -/
theorem v111_attempt_piece_disjoint (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) : Pairwise (fun a d : Fin (L+1) × C =>
      Disjoint (v111AttemptPiece K cell coeff terminal b L s T j a)
        (v111AttemptPiece K cell coeff terminal b L s T j d)) := by
  intro a d hne
  rw [Set.disjoint_left]
  intro x hx hy
  have hdepth : a.1.val = d.1.val := Option.some.inj (hx.2.1.symm.trans hy.2.1)
  apply hne
  apply Prod.ext
  · exact Fin.ext hdepth
  · exact hx.2.2.symm.trans (by simpa only [hdepth] using hy.2.2)

/-- The union of active roots at a generation. -/
noncomputable def v111AttemptLevel (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) : Set Ω :=
  ⋃ a : Fin (L+1) × C, v111AttemptPiece K cell coeff terminal b L s T j a

theorem v111_level_iff (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (hs : s ≤ L) (x : Ω) :
    x ∈ v111AttemptLevel K cell coeff terminal b L s T j ↔
      x ∈ K ∧ ∃ d, v1101AttemptPath cell coeff terminal b L s T x j = some d := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    exact ⟨ha.1,a.1.val,ha.2.1⟩
  · rintro ⟨hx,d,hd⟩
    have hle := (v1101_attempt_path_depth cell coeff terminal b L s T hs x j d hd).2
    exact Set.mem_iUnion.mpr ⟨(⟨d,by omega⟩,cell d x),hx,hd,rfl⟩

theorem v111_level_zero (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T : ℕ) (hs : s ≤ L) :
    v111AttemptLevel K cell coeff terminal b L s T 0 = K := by
  ext x
  rw [v111_level_iff K cell coeff terminal b L s T 0 hs]
  simp [v1101AttemptPath]

/-- Exact child-union identity from the optional path recursion. No
assumed tree parent map or generation contraction is used. -/
theorem v111_level_succ (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (hs : s ≤ L) :
    v111AttemptLevel K cell coeff terminal b L s T (j+1) =
      ⋃ a : Fin (L+1) × C, v1101RestartUnion
        (v111AttemptPiece K cell coeff terminal b L s T j a)
        cell coeff terminal b L a.1.val T := by
  ext x
  rw [v111_level_iff K cell coeff terminal b L s T (j+1) hs]
  constructor
  · rintro ⟨hx,d,hd⟩
    cases hp : v1101AttemptPath cell coeff terminal b L s T x j with
    | none => simp [v1101AttemptPath,hp] at hd
    | some u =>
      have hu := (v1101_attempt_path_depth cell coeff terminal b L s T hs x j u hp).2
      let e := v110StageDepth cell coeff terminal b L u x T
      rw [v1101AttemptPath,hp] at hd
      change (if e < L ∧ ¬ terminal e (cell e x) then some e else none) = some d at hd
      by_cases h : e < L ∧ ¬ terminal e (cell e x)
      · exact Set.mem_iUnion.mpr ⟨(⟨u,by omega⟩,cell u x),⟨hx,hp,rfl⟩,h.1,h.2⟩
      · simp [h] at hd
  · intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨hK,hp,_⟩,hd,ht⟩ := ha
    refine ⟨hK,v110StageDepth cell coeff terminal b L a.1.val x T,?_⟩
    rw [v1101AttemptPath,hp]
    change (if v110StageDepth cell coeff terminal b L a.1.val x T < L ∧
      ¬ terminal (v110StageDepth cell coeff terminal b L a.1.val x T)
        (cell (v110StageDepth cell coeff terminal b L a.1.val x T) x)
      then some (v110StageDepth cell coeff terminal b L a.1.val x T) else none) = _
    rw [if_pos ⟨hd,ht⟩]

/-- Additivity of real integrals over a finite pairwise-disjoint family,
including empty pieces. This is used for both length and energy. -/
theorem v111_disjoint_integral {A : Type*} [Fintype A]
    (μ : Measure Ω) (S : A → Set Ω) (hm : ∀ a, MeasurableSet (S a))
    (hd : Pairwise (fun a c => Disjoint (S a) (S c)))
    (f : Ω → ℝ) (hf : Integrable f μ) :
    (∫ x in (⋃ a, S a), f x ∂μ) = ∑ a, ∫ x in S a, f x ∂μ := by
  classical
  have hu : MeasurableSet (⋃ a, S a) := MeasurableSet.iUnion hm
  have he : (⋃ a, S a).indicator f = fun x => ∑ a, (S a).indicator f x := by
    funext x
    by_cases hx : x ∈ ⋃ a, S a
    · obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
      rw [Set.indicator_of_mem hx, Finset.sum_eq_single a, Set.indicator_of_mem ha]
      · intro c _ hc
        exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hd hc) h ha) _
      · simp
    · rw [Set.indicator_of_notMem hx]
      symm
      apply Finset.sum_eq_zero
      intro a _
      exact Set.indicator_of_notMem (fun h => hx (Set.mem_iUnion.mpr ⟨a,h⟩)) _
  rw [← integral_indicator hu, he, integral_finset_sum _ (fun a _ => hf.indicator (hm a))]
  exact Finset.sum_congr rfl (fun a _ => integral_indicator (hm a))

/-- From actual local restart contractions to a global packing bound
for any integrable nonnegative density. In particular f=1 and f=‖g‖²
use the same geometric tree, without an extra depth factor. -/
theorem v111_attempt_integral_packing (μ : Measure Ω)
    (K : Set Ω) (hK : MeasurableSet K) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T : ℕ) (hs : s ≤ L)
    (href : ∀ i k, i ≤ k → ∀ x y, cell k x = cell k y → cell i x = cell i y)
    (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (f : Ω → ℝ) (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlocal : ∀ j (a : Fin (L+1) × C),
      let R := v111AttemptPiece K cell coeff terminal b L s T j a
      (∫ x in v1101RestartUnion R cell coeff terminal b L a.1.val T, f x ∂μ) ≤
        ρ * ∫ x in R, f x ∂μ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑ a : Fin (L+1) × C,
      ∫ x in v111AttemptPiece K cell coeff terminal b L s T j a, f x ∂μ) ≤
      (∫ x in K, f x ∂μ)/(1-ρ) := by
  classical
  let P := v111AttemptPiece K cell coeff terminal b L s T
  let U := v111AttemptLevel K cell coeff terminal b L s T
  let M : ℕ → ℝ := fun j => ∫ x in U j, f x ∂μ
  have hp (j : ℕ) (a : Fin (L+1) × C) : MeasurableSet (P j a) :=
    v111_attempt_piece_measurable K hK cell coeff terminal b L s T j a href hm
  have hsum (j : ℕ) : M j = ∑ a, ∫ x in P j a, f x ∂μ :=
    v111_disjoint_integral μ (P j) (hp j)
      (v111_attempt_piece_disjoint K cell coeff terminal b L s T j) f hf
  have hM0 : M 0 = ∫ x in K, f x ∂μ := by
    dsimp [M,U]; rw [v111_level_zero K cell coeff terminal b L s T hs]
  have hstep (j : ℕ) : M (j+1) ≤ ρ*M j := by
    let S := fun a : Fin (L+1) × C => v1101RestartUnion (P j a) cell coeff terminal b L a.1.val T
    have hS (a : Fin (L+1) × C) : MeasurableSet (S a) :=
      v1101_restart_union_measurable _ (hp j a) cell coeff terminal b L _ T
        (Nat.le_of_lt_succ a.1.isLt) href hm
    have hdis : Pairwise (fun a d => Disjoint (S a) (S d)) := by
      intro a d had
      exact (v111_attempt_piece_disjoint K cell coeff terminal b L s T j had).mono
        (fun _ hx => hx.1) (fun _ hx => hx.1)
    change (∫ x in U (j+1), f x ∂μ) ≤ ρ*M j
    rw [show U (j+1) = ⋃ a, S a from v111_level_succ K cell coeff terminal b L s T j hs,
      v111_disjoint_integral μ S hS hdis f hf, hsum j, Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => hlocal j a)
  have h0 : 0 ≤ M 0 := by rw [hM0]; exact integral_nonneg hf0
  have h := packing_of_contracted_generations M ρ hρ0 hρ1 h0 hstep N
  rw [hM0] at h
  simpa only [hsum] using h

end V111Packing
end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
section V111PathCongruence
variable {Ω C X : Type*} [NormedAddCommGroup X]
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A first stop is unchanged when its predicates agree along the path. -/
theorem v111_first_stop_congr (cell : ℕ → Ω → C) (p q : ℕ → C → Prop)
    (T : ℕ) (x : Ω) (h : ∀ i, p i (cell i x) ↔ q i (cell i x)) :
    v21FirstStop cell p T x = v21FirstStop cell q T x := by
  apply le_antisymm
  · apply v21_first_stop_le
    rcases v21_first_stop_eligible cell q T x with hq | hq
    · exact Or.inl ⟨hq.1,(h _).mpr hq.2⟩
    · exact Or.inr hq
  · apply v21_first_stop_le
    rcases v21_first_stop_eligible cell p T x with hp | hp
    · exact Or.inl ⟨hp.1,(h _).mp hp.2⟩
    · exact Or.inr hp

/-- Restricting a representative to an enclosing attempt root does not
change the first-motion algorithm if all its descendant coefficients
agree. The agreement needs only the finite path, not all cells. -/
theorem v111_stage_coeff_congr (cell : ℕ → Ω → C) (c c' : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s : ℕ) (x : Ω)
    (h : ∀ d, s ≤ d → c d (cell d x) = c' d (cell d x)) (j : ℕ) :
    v110StageDepth cell c terminal b L s x j = v110StageDepth cell c' terminal b L s x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [v110StageDepth]
    rw [← ih]
    let d := v110StageDepth cell c terminal b L s x j
    have hdepth : ∀ i, s ≤ v110StageDepth cell c terminal b L s x i := by
      intro i
      induction i with
      | zero => exact le_rfl
      | succ i hi => exact hi.trans (v110_stage_ge cell c terminal b L s x i)
    have hd : s ≤ d := hdepth j
    change v110NextDepth cell c terminal b L d x = v110NextDepth cell c' terminal b L d x
    unfold v110NextDepth
    by_cases ha : d < L ∧ ¬ terminal d (cell d x)
    · rw [if_pos ha,if_pos ha]
      congr 1
      apply v111_first_stop_congr
      intro i
      rw [h d hd,h (d+1+i) (by omega)]
    · rw [if_neg ha,if_neg ha]

/-- The root cell is inherited by every finer cell on its path. -/
theorem v111_descendant_in_piece [Fintype C] [DecidableEq C]
    [MeasurableSpace Ω] (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T j : ℕ) (a : Fin (L+1) × C)
    (href : ∀ i k, i ≤ k → ∀ x y, cell k x = cell k y → cell i x = cell i y)
    (hK : ∀ x ∈ K, ∀ d ≥ s, {y | cell d y = cell d x} ⊆ K)
    (hs : s ≤ L) (x : Ω)
    (hx : x ∈ v111AttemptPiece K cell coeff terminal b L s T j a)
    (d : ℕ) (hd : a.1.val ≤ d) :
    {y | cell d y = cell d x} ⊆ v111AttemptPiece K cell coeff terminal b L s T j a := by
  have hdepth := (v1101_attempt_path_depth cell coeff terminal b L s T hs x j a.1.val hx.2.1).1
  have hsd : s ≤ d := by omega
  intro y hy
  have he := href a.1.val d hd y x hy
  exact ⟨hK x hx.1 d hsd hy,
    v1101_attempt_path_cell cell coeff terminal b L s T href j a.1.val x y hx.2.1 he,
    he.trans hx.2.2⟩

/-- At a retained row choose the last stage not deeper than the row.
The full block of T transitions cannot have been reached before the row
unless the row belongs to a later attempt. -/
theorem v111_last_anchor (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T r : ℕ) (x : Ω)
    (hs : s ≤ r) (hT : 0 < T) (hb : 0 ≤ b)
    (hafter : r < v110StageDepth cell coeff terminal b L s x T) :
    ∃ j < T, v110StageDepth cell coeff terminal b L s x j ≤ r ∧
      r < v110StageDepth cell coeff terminal b L s x (j+1) ∧
      ‖coeff r (cell r x) - coeff (v110StageDepth cell coeff terminal b L s x j)
        (cell (v110StageDepth cell coeff terminal b L s x j) x)‖ ≤ b := by
  classical
  let E := (Finset.range (T+1)).filter (fun j => v110StageDepth cell coeff terminal b L s x j ≤ r)
  have h0 : 0 ∈ E := by simp [E,v110StageDepth,hs]
  let j := E.max' ⟨0,h0⟩
  have hj := Finset.mem_filter.mp (Finset.max'_mem E ⟨0,h0⟩)
  have hjT : j < T := by
    have hjle := Finset.mem_range.mp hj.1
    by_contra hn
    have he : j = T := by omega
    exact (not_le_of_gt hafter) (he ▸ hj.2)
  have hn : r < v110StageDepth cell coeff terminal b L s x (j+1) := by
    by_contra hn
    have he : j+1 ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_of_not_gt hn⟩
    have hh := Finset.le_max' E (j+1) he
    omega
  refine ⟨j,hjT,hj.2,hn,?_⟩
  rcases lt_or_eq_of_le hj.2 with hlt | he
  · exact (v110_before_next_small cell coeff terminal b L _ x r hlt hn).2
  · rw [he,sub_self,norm_zero]; exact hb

end V111PathCongruence
end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
section V111ActualPacking
variable {Ω C : Type*} [MeasurableSpace Ω] [Fintype C] [DecidableEq C]
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Integral on a root equals its restricted L² energy. -/
theorem v111_restrict_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) (S : Set Ω) (hS : MeasurableSet S) (g : Lp H 2 μ) :
    ‖v23RestrictL2 μ S hS g‖^2 = ∫ x in S, ‖g x‖^2 ∂μ := by
  rw [v98_L2_norm_sq_integral μ,← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [v23_restrict_ae μ S hS g] with x hx
  by_cases hm : x ∈ S
  · rw [hx,Set.indicator_of_mem hm,Set.indicator_of_mem hm]
  · rw [hx,Set.indicator_of_notMem hm,Set.indicator_of_notMem hm,norm_zero,zero_pow (by decide : 2 ≠ 0)]

/-- Apply V110.1's local contraction to the same coefficient field that
actually defines every recursive attempt piece. Invariance on descendant
cells removes the former independent local-budget hypothesis. Positive
mass of each occupied cell and closure of the initial root are explicit. -/
theorem v111_actual_piece_contract {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : Set Ω) (hK : MeasurableSet K)
    (cell : ℕ → Ω → C) (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (g : Lp (V44Value n) 2 μ) (k : ℕ) (terminal : ℕ → C → Prop)
    (D a τ : ℝ) (hD : 0 < D) (ha : 0 < a) (hτ : 0 < τ)
    (hε : ∀ i, 1/D ≤ ε i) (hcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a)
    (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x))
    (hKcell : ∀ x ∈ K, ∀ d ≥ s, {y | cell d y = cell d x} ⊆ K)
    (hpos : ∀ x ∈ K, ∀ d, μ {y | cell d y = cell d x} ≠ 0)
    (ρ : ℝ) (hρ : ((k+1:ℕ):ℝ)^2*(v20PaperL T)^(2*k)*(4*D^5)^2/
      ((T:ℝ)*(D⁻¹*τ)^2) ≤ ρ) (j : ℕ) (p : Fin (L+1) × C) :
    let coeff := v1101ActualCoeff μ cell hm mask φ ε hΦ g k
    let R := v111AttemptPiece K cell coeff terminal (τ*a) L s T j p
    let S := v1101RestartUnion R cell coeff terminal (τ*a) L p.1.val T
    (μ S).toReal ≤ ρ*(μ R).toReal ∧
      (∫ x in S, ‖g x‖^2 ∂μ) ≤ ρ*(∫ x in R, ‖g x‖^2 ∂μ) := by
  classical
  dsimp only
  let coeff := v1101ActualCoeff μ cell hm mask φ ε hΦ g k
  let R := v111AttemptPiece K cell coeff terminal (τ*a) L s T j p
  let S := v1101RestartUnion R cell coeff terminal (τ*a) L p.1.val T
  have hR := v111_attempt_piece_measurable K hK cell coeff terminal (τ*a) L s T j p href hm
  let z := v23RestrictL2 μ R hR g
  let coeff' := v1101ActualCoeff μ cell hm mask φ ε hΦ z k
  have hcoeff (x : Ω) (hx : x ∈ R) (d : ℕ) (hd : p.1.val ≤ d) :
      coeff' d (cell d x) = coeff d (cell d x) := by
    have hsub := v111_descendant_in_piece K cell coeff terminal (τ*a) L s T j p href hKcell hs x hx d hd
    have hne (i : Fin n) : ε i ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 1/D) (hε i))
    unfold coeff' coeff v1101ActualCoeff
    exact congrArg (WithLp.toLp 2) (v1101_coeff_root_invariant μ _ R (hm d (cell d x)) hR
      hsub (hpos x hx.1 d) (fun l => mask d l (cell d x)) φ ε hne hΦ g k)
  have hS_eq : S = v1101RestartUnion R cell coeff' terminal (τ*a) L p.1.val T := by
    ext x
    by_cases hx : x ∈ R
    · have he := v111_stage_coeff_congr cell coeff' coeff terminal (τ*a) L p.1.val x
        (hcoeff x hx) T
      simp [S,v1101RestartUnion,hx,he]
    · simp [S,v1101RestartUnion,hx]
  obtain ⟨hS,hM,hE⟩ := v1101_actual_restart_budget μ R hR cell hm mask φ ε hΦ g k terminal
    D a τ hD ha hτ hε hcap L p.1.val T (Nat.le_of_lt_succ p.1.isLt) hT href hinherit
  change (μ S).toReal ≤ _ ∧ _
  constructor
  · rw [hS_eq]
    exact hM.trans (mul_le_mul_of_nonneg_right hρ ENNReal.toReal_nonneg)
  · rw [hS_eq,← v111_restrict_energy μ _ hS g,← v111_restrict_energy μ R hR g]
    exact hE.trans (mul_le_mul_of_nonneg_right hρ (sq_nonneg _))

/-- Both actual budgets on a size segment, over all finitely many
possible generations. The factor is independent of the horizon L. -/
theorem v111_actual_segment_packing {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : Set Ω) (hK : MeasurableSet K)
    (cell : ℕ → Ω → C) (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (g : Lp (V44Value n) 2 μ) (k : ℕ) (terminal : ℕ → C → Prop)
    (D a τ : ℝ) (hD : 0 < D) (ha : 0 < a) (hτ : 0 < τ)
    (hε : ∀ i, 1/D ≤ ε i) (hcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a)
    (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x))
    (hKcell : ∀ x ∈ K, ∀ d ≥ s, {y | cell d y = cell d x} ⊆ K)
    (hpos : ∀ x ∈ K, ∀ d, μ {y | cell d y = cell d x} ≠ 0)
    (hhalf : ((k+1:ℕ):ℝ)^2*(v20PaperL T)^(2*k)*(4*D^5)^2/
      ((T:ℝ)*(D⁻¹*τ)^2) ≤ 1/2) :
    let coeff := v1101ActualCoeff μ cell hm mask φ ε hΦ g k
    let P := v111AttemptPiece K cell coeff terminal (τ*a) L s T
    (∑ j ∈ Finset.range (L+1), ∑ p : Fin (L+1) × C, (μ (P j p)).toReal) ≤ 2*(μ K).toReal ∧
    (∑ j ∈ Finset.range (L+1), ∑ p : Fin (L+1) × C, ∫ x in P j p, ‖g x‖^2 ∂μ) ≤
      2*‖g‖^2 := by
  classical
  dsimp only
  let coeff := v1101ActualCoeff μ cell hm mask φ ε hΦ g k
  let P := v111AttemptPiece K cell coeff terminal (τ*a) L s T
  have hc (j : ℕ) (p : Fin (L+1) × C) := v111_actual_piece_contract μ K hK cell hm mask φ ε hΦ g k terminal
    D a τ hD ha hτ hε hcap L s T hs hT href hinherit hKcell hpos (1/2) hhalf j p
  have hi : Integrable (fun x => ‖g x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).1).mp (Lp.memLp g)
  constructor
  · have h := v111_attempt_integral_packing μ K hK cell coeff terminal (τ*a) L s T hs href hm
      (fun _ => (1:ℝ)) (integrable_const _) (fun _ => by norm_num) (1/2) (by norm_num) (by norm_num)
      (fun j p => by simpa [integral_const,Measure.real,smul_eq_mul] using (hc j p).1) (L+1)
    simpa [integral_const,Measure.real,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  · have h := v111_attempt_integral_packing μ K hK cell coeff terminal (τ*a) L s T hs href hm
      (fun x => ‖g x‖^2) hi (fun x => sq_nonneg _) (1/2) (by norm_num) (by norm_num)
      (fun j p => (hc j p).2) (L+1)
    have hKle : (∫ x in K, ‖g x‖^2 ∂μ) ≤ ‖g‖^2 := by
      rw [v98_L2_norm_sq_integral μ,← integral_indicator hK]
      apply integral_mono_ae (hi.indicator hK) hi
      filter_upwards [] with x
      by_cases hx : x ∈ K <;> simp [hx,sq_nonneg]
    calc
      _ ≤ (∫ x in K, ‖g x‖^2 ∂μ)/(1-1/2) := h
      _ ≤ 2*‖g‖^2 := by linarith

end V111ActualPacking
end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
section V111RowOwner
variable {Ω C X : Type*} [MeasurableSpace Ω] [Fintype C]
  [DecidableEq C] [NormedAddCommGroup X]
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The maximum eligible attempt owns a whole row, and its final stage
is strictly below the row in the tree (greater numerical depth).
Terminal cells of the size segment cannot precede a retained row. -/
theorem v111_owned_row_last_anchor (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T r : ℕ) (hs : s ≤ r) (hr : r < L) (hT : 0 < T) (hb : 0 ≤ b)
    (x : Ω) (hx : x ∈ K)
    (hterminal : ∀ d, s ≤ d → d ≤ r → ¬ terminal d (cell d x)) :
    ∃ j : Fin (L+1), ∃ p : Fin (L+1) × C,
      x ∈ v111AttemptPiece K cell coeff terminal b L s T j.val p ∧ p.1.val ≤ r ∧
      ∃ i : Fin (T+1), i.val < T ∧
        v110StageDepth cell coeff terminal b L p.1.val x i.val ≤ r ∧
        r < v110StageDepth cell coeff terminal b L p.1.val x (i.val+1) ∧
        ‖coeff r (cell r x) - coeff (v110StageDepth cell coeff terminal b L p.1.val x i.val)
          (cell (v110StageDepth cell coeff terminal b L p.1.val x i.val) x)‖ ≤ b := by
  classical
  obtain ⟨j,hj,hmax⟩ := v1101_owner_generation cell coeff terminal b L s T r x hs
  obtain ⟨hjrange,d,hd,hpath⟩ := Finset.mem_filter.mp hj
  have hjle := Finset.mem_range.mp hjrange
  have hds := (v1101_attempt_path_depth cell coeff terminal b L s T (by omega) x j d hpath).1
  have hdL : d ≤ L := by omega
  let e := v110StageDepth cell coeff terminal b L d x T
  have he : r < e := by
    by_contra h
    have her : e ≤ r := le_of_not_gt h
    have hsd : s ≤ d := by omega
    have hde : d ≤ e := by
      have hh : ∀ k, d ≤ v110StageDepth cell coeff terminal b L d x k := by
        intro k
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact ih.trans (v110_stage_ge cell coeff terminal b L d x k)
      exact hh T
    have hactive : e < L ∧ ¬ terminal e (cell e x) :=
      ⟨by omega,hterminal e (hsd.trans hde) her⟩
    have hn : v1101AttemptPath cell coeff terminal b L s T x (j+1) = some e := by
      rw [v1101AttemptPath,hpath]
      change (if e < L ∧ ¬ terminal e (cell e x) then some e else none) = some e
      rw [if_pos hactive]
    have hj1 : j+1 < L+1 := by
      have hh := (v1101_attempt_path_depth cell coeff terminal b L s T (by omega) x (j+1) e hn).1
      have hm : j+1 ≤ (j+1)*T := by
        calc
          j+1 = (j+1)*1 := by simp
          _ ≤ (j+1)*T := Nat.mul_le_mul_left _ (by omega)
      omega
    have helig : j+1 ∈ v1101EligibleAttempts cell coeff terminal b L s T r x :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1,⟨e,her,hn⟩⟩
    have hh := hmax _ helig
    omega
  obtain ⟨i,hi,hlo,hhi,hsmall⟩ := v111_last_anchor cell coeff terminal b L d T r x hd hT hb he
  exact ⟨⟨j,hjle⟩,(⟨d,by omega⟩,cell d x),⟨hx,hpath,rfl⟩,hd,⟨i,by omega⟩,hi,hlo,hhi,hsmall⟩

/-- Restriction of the original row contraction to any chosen owner
family. There is no factor counting the number of owners. -/
theorem v111_subfamily_bessel {Row X' : Type*} [Fintype Row]
    [NormedAddCommGroup X'] {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (B : (r : Row) → X' → Y r) (hB : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2)
    (p : Row → Prop) [DecidablePred p] (z : X') :
    (∑ r : {r // p r}, ‖B r.val z‖^2) ≤ ‖z‖^2 := by
  classical
  have h : (∑ r : {r // p r}, ‖B r.val z‖^2) =
      ∑ r ∈ Finset.univ.filter p, ‖B r z‖^2 := by
    rw [← Finset.sum_subtype]
    simp
  rw [h]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun r _ _ => sq_nonneg _)).trans (hB z)

end V111RowOwner
end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- Convert the actual integral packing budgets into the row-energy
bound for one size segment. The input hrow is the *local* row estimate
on each owner family, not an assumed global packing estimate. -/
theorem v111_segment_rows_of_packing {Ω C X Row H : Type*}
    [MeasurableSpace Ω] [Fintype C] [DecidableEq C] [NormedAddCommGroup X]
    [Fintype Row] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : Set Ω) (cell : ℕ → Ω → C)
    (coeff : ℕ → C → X) (terminal : ℕ → C → Prop) (b : ℝ)
    (L s T : ℕ) (g : Lp H 2 μ)
    (owner : Row → Fin (L+1) × (Fin (L+1) × C)) (cost : Row → ℝ)
    (D a U : ℝ) (hD : 2 ≤ D) (hU : 0 ≤ U)
    (hmass : (∑ j : Fin (L+1), ∑ p : Fin (L+1) × C,
      (μ (v111AttemptPiece K cell coeff terminal b L s T j.val p)).toReal) ≤ 2*(μ K).toReal)
    (henergy : (∑ j : Fin (L+1), ∑ p : Fin (L+1) × C,
      ∫ x in v111AttemptPiece K cell coeff terminal b L s T j.val p, ‖g x‖^2 ∂μ) ≤ 2*‖g‖^2)
    (hrow : ∀ i : Fin (L+1) × (Fin (L+1) × C),
      let R := v111AttemptPiece K cell coeff terminal b L s T i.1.val i.2
      (∑ r ∈ Finset.univ.filter (fun r => owner r = i), cost r) ≤
        2*U*(∫ x in R, ‖g x‖^2 ∂μ)+2*(D⁻¹)^20*D^3*(a^2*(μ R).toReal)) :
    (∑ r, cost r) ≤ 4*U*‖g‖^2+4*(D⁻¹)^20*D^3*(a^2*(μ K).toReal) := by
  classical
  let R := fun i : Fin (L+1) × (Fin (L+1) × C) => v111AttemptPiece K cell coeff terminal b L s T i.1.val i.2
  let energy := fun i => ∫ x in R i, ‖g x‖^2 ∂μ
  let mass := fun i => a^2*(μ (R i)).toReal
  have he : (∑ i, energy i) ≤ 2*‖g‖^2 := by
    simpa only [Fintype.sum_prod_type,energy,R] using henergy
  have hm : (∑ i, mass i) ≤ 2*(a^2*(μ K).toReal) := by
    dsimp only [mass]
    rw [← Finset.mul_sum]
    have hh : (∑ i, (μ (R i)).toReal) ≤ 2*(μ K).toReal := by
      simpa only [Fintype.sum_prod_type,R] using hmass
    calc
      _ ≤ a^2*(2*(μ K).toReal) := mul_le_mul_of_nonneg_left hh (sq_nonneg a)
      _ = _ := by ring
  exact v103_attempt_owner_sum owner cost energy mass U D (‖g‖^2) (a^2*(μ K).toReal)
    hU hD he hm hrow

/-- The scalar logarithmic estimate obtained by summing actual segment
row bounds. Unlike the full paper target, this still takes the local
segment row estimates and the cutoff envelope as hypotheses. -/
theorem v111_global_square_bound {K : Type*} [Fintype K]
    (rowEnergy rep avg : K → ℝ) (D U Z : ℝ) (hD : 2 ≤ D) (hU : 0 ≤ U)
    (hrep : (∑ k, rep k) ≤ (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*Z^2)
    (havg : (∑ k, avg k) ≤ (16/3)*Z^2)
    (hrow : ∀ k, rowEnergy k ≤ 4*U*rep k+4*(D⁻¹)^20*D^3*avg k) :
    (∑ k, rowEnergy k) ≤
      (4*U*(8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17)*Z^2 :=
  v46_global_compression_budget rowEnergy rep avg D (3+7*Real.log D/Real.log 2) U Z
    hD hU hrep havg hrow

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- Lift a pointwise synthesis on a row cell to an equality of restricted
Bochner L² elements. The global columns can be birth-masked; only their
values on the row matter for nonzero coefficients. -/
theorem v111_restrict_synthesis {Ω H I : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    (μ : Measure Ω) (u : Set Ω) (hu : MeasurableSet u) (Φ : I → Lp H 2 μ)
    (c : I → ℂ) (w : Lp H 2 μ)
    (h : ∀ᵐ x ∂μ, x ∈ u → w x = ∑ i, c i • Φ i x) :
    v23RestrictL2 μ u hu w = ∑ i, c i • v23RestrictL2 μ u hu (Φ i) := by
  classical
  apply Lp.ext
  have hs (i : I) : ∀ᵐ x ∂μ, (c i • v23RestrictL2 μ u hu (Φ i)) x =
      c i • u.indicator (fun y => Φ i y) x := by
    filter_upwards [Lp.coeFn_smul (c i) (v23RestrictL2 μ u hu (Φ i)),
      v23_restrict_ae μ u hu (Φ i)] with x h1 h2
    rw [h1,h2]
  filter_upwards [v23_restrict_ae μ u hu w,
    v105_lp_sum_ae μ (fun i => c i • v23RestrictL2 μ u hu (Φ i)),ae_all_iff.mpr hs,h] with x hw hsum hc hx
  rw [hw,hsum]
  by_cases hm : x ∈ u
  · rw [Set.indicator_of_mem hm,hx hm]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc i,Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [hc i,Set.indicator_of_notMem hm,smul_zero]

/-- Nonzero coefficients of a local mask may use the raw private column
on its cell but the global error calculation must use the extension by
zero from its birth set. This bridge avoids imposing a false global
cardinality bound on all private coordinates. -/
theorem v111_birth_synthesis {Ω H I : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    (μ : Measure Ω) (u : Set Ω) (hu : MeasurableSet u)
    (birth : I → Set Ω) (hb : ∀ i, MeasurableSet (birth i))
    (Φ : I → Ω → H) (hΦ : ∀ i, MemLp (Φ i) 2 μ)
    (c : I → ℂ) (w : Lp H 2 μ)
    (h : ∀ᵐ x ∂μ, x ∈ u → w x = ∑ i, c i • Φ i x)
    (hs : ∀ i, c i ≠ 0 → u ⊆ birth i) :
    v23RestrictL2 μ u hu w = ∑ i, c i • v23RestrictL2 μ u hu
      (v44L2Columns μ (fun i => (birth i).indicator (Φ i))
        (fun i => (hΦ i).indicator (hb i)) i) := by
  classical
  apply v111_restrict_synthesis
  have he (i : I) := MemLp.coeFn_toLp ((hΦ i).indicator (hb i))
  filter_upwards [ae_all_iff.mpr he,h] with x hx hw hm
  rw [hw hm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : c i = 0
  · simp [hc]
  · change c i • Φ i x = c i • (((hΦ i).indicator (hb i)).toLp ((birth i).indicator (Φ i))) x
    rw [hx i,Set.indicator_of_mem (hs i hc hm)]

/-- The local estimate for one attempt with the stage index constructed
from its last anchor. The row cells and the fact that their T-th stage
lies below them are the ownership input, now furnished by
v111_owned_row_last_anchor. The actual stage coefficients and local
synthesis are derived, not assumed. -/
theorem v111_actual_attempt_rows {Ω C Row : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Set Ω) (hR : MeasurableSet R)
    (cell : ℕ → Ω → C) (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (birth : Fin n → Set Ω) (hb : ∀ i, MeasurableSet (birth i))
    (hbirth : ∀ d l c i, i ∈ mask d l c → {x | cell d x = c} ⊆ birth i)
    (g : Lp (V44Value n) 2 μ) (k : ℕ) (terminal : ℕ → C → Prop)
    (D a τ : ℝ) (hD : 0 ≤ D) (hb0 : 0 ≤ τ*a)
    (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x))
    (rdepth : Row → ℕ) (point : Row → Ω)
    (hdepth : ∀ r, s ≤ rdepth r)
    (hsub : ∀ r, {x | cell (rdepth r) x = cell (rdepth r) (point r)} ⊆ R)
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2)
    (hlocal : ∀ r z, B r (v23RestrictL2 μ {x | cell (rdepth r) x = cell (rdepth r) (point r)}
      (hm _ _) z) = B r z)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcap : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (hafter : ∀ r, rdepth r < v110StageDepth cell
      (v1101ActualCoeff μ cell hm mask φ ε hΦ (v23RestrictL2 μ R hR g) k)
      terminal (τ*a) L s (point r) T) :
    (∑ r, ‖B r (v1101LocalProduct (v1101LocalColumns μ
      {x | cell (rdepth r) x = cell (rdepth r) (point r)} (hm _ _)
      (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
      (v44PrivateColumn φ ε) hΦ) g (k+1))‖^2) ≤
    2*(v20PaperL T)^(2*(k+1))*‖v23RestrictL2 μ R hR g‖^2 +
      2*τ^2*a^2*D^3*(μ R).toReal := by
  classical
  let z := v23RestrictL2 μ R hR g
  let coeff := v1101ActualCoeff μ cell hm mask φ ε hΦ z k
  let label := v110StageLabel cell coeff terminal (τ*a) L s hs
  let F := v54MaskedColumns (fun t a => {x | label t x = a}) (v110StageMask label mask)
    (v44PrivateColumn φ ε)
  let u := fun r : Row => {x | cell (rdepth r) x = cell (rdepth r) (point r)}
  let hu : ∀ r, MeasurableSet (u r) := fun r => hm _ _
  let actual := fun r : Row => v1101LocalProduct (v1101LocalColumns μ (u r) (hu r)
    (fun l => mask (rdepth r) l (cell (rdepth r) (point r))) (v44PrivateColumn φ ε) hΦ) g (k+1)
  obtain ⟨hc,hr,hsyn⟩ := v1101_stage_actual_synthesis μ cell hm mask φ ε hΦ z k terminal
    (τ*a) L s hs href hinherit
  have hex (r : Row) := v111_last_anchor cell coeff terminal (τ*a) L s T (rdepth r) (point r)
    (hdepth r) hT hb0 (hafter r)
  let j := fun r : Row => Classical.choose (hex r)
  have hj (r : Row) := Classical.choose_spec (hex r)
  let N : Row → Fin (T+1) := fun r => ⟨j r,by have h := (hj r).1; omega⟩
  let d := fun r : Row => v110StageDepth cell coeff terminal (τ*a) L s (point r) (j r)
  let c := fun r : Row => (coeff (rdepth r) (cell (rdepth r) (point r))).ofLp
  let e := fun r : Row => (coeff (d r) (cell (d r) (point r))).ofLp
  let Ψ := v44L2Columns μ (fun i => (birth i).indicator (v44PrivateColumn φ ε i))
    (fun i => (hΦ i).indicator (hb i))
  have hsmall (r : Row) : (∑ i, ‖c r i-e r i‖^2) ≤ (τ*a)^2 := by
    have h := (hj r).2.2.2
    have heq : ‖coeff (rdepth r) (cell (rdepth r) (point r)) -
        coeff (d r) (cell (d r) (point r))‖^2 = ∑ i, ‖c r i-e r i‖^2 := by
      simp [EuclideanSpace.norm_eq,c,e,Real.sq_sqrt,Finset.sum_nonneg]
    rw [← heq]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hraw (i : Fin n) : ∀ᵐ x ∂μ, Ψ i x = (birth i).indicator (v44PrivateColumn φ ε i) x :=
    MemLp.coeFn_toLp ((hΦ i).indicator (hb i))
  have hcap' (i : Fin n) : ∀ᵐ x ∂μ, ‖Ψ i x‖ ≤ D := by
    filter_upwards [hraw i,hcap i] with x hx hbound
    by_cases h : x ∈ birth i
    · rw [hx,Set.indicator_of_mem h]; exact hbound h
    · rw [hx,Set.indicator_of_notMem h,norm_zero]; exact hD
  have hzero (i : Fin n) : ∀ᵐ x ∂μ, x ∉ birth i → Ψ i x = 0 := by
    filter_upwards [hraw i] with x hx h
    rw [hx,Set.indicator_of_notMem h]
  have hactual (r : Row) : v23RestrictL2 μ (u r) (hu r) (actual r) =
      ∑ i, c r i • v23RestrictL2 μ (u r) (hu r) (Ψ i) := by
    apply v111_birth_synthesis μ (u r) (hu r) birth hb (v44PrivateColumn φ ε) hΦ (c r) (actual r)
    · have hz : ∀ᵐ x ∂μ, x ∈ u r → g x = z x := by
        filter_upwards [v23_restrict_ae μ R hR g] with x hx hmem
        rw [show z x = R.indicator (fun y => g y) x from hx,Set.indicator_of_mem (hsub r hmem)]
      have hcongr := v1101_local_product_congr μ (u r) (hu r)
        (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
        (v44PrivateColumn φ ε) hΦ g z hz (k+1)
      have hrepr := (v1101_local_coeff_spec μ (u r) (hu r)
        (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
        (v44PrivateColumn φ ε) hΦ z k).2
      filter_upwards [hcongr,hrepr] with x hx hy hmem
      exact (hx hmem).trans (hy hmem)
    · intro i hi
      apply hbirth (rdepth r) k (cell (rdepth r) (point r)) i
      by_contra hn
      exact hi ((v1101_local_coeff_spec μ (u r) (hu r)
        (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
        (v44PrivateColumn φ ε) hΦ z k).1 i hn)
  have hanchor (r : Row) : v23RestrictL2 μ (u r) (hu r)
      (v50AnchorOrderedProduct μ F hc (N r) (k+1) z) =
      ∑ i, e r i • v23RestrictL2 μ (u r) (hu r) (Ψ i) := by
    apply v111_birth_synthesis μ (u r) (hu r) birth hb (v44PrivateColumn φ ε) hΦ (e r)
    · rw [v1101_ordered_product_eq]
      filter_upwards [hsyn (j r)] with x hx hmem
      have hlabel : label (j r) x = label (j r) (point r) :=
        (v110_stage_fiber cell coeff terminal (τ*a) L s hs href (j r) (point r) x).mpr
          (href (d r) (rdepth r) (hj r).2.1 x (point r) hmem)
      rw [hx,hlabel]
      rfl
    · intro i hi x hx
      have hmask : i ∈ mask (d r) k (cell (d r) (point r)) := by
        by_contra hn
        exact hi ((v1101_local_coeff_spec μ {x | cell (d r) x = cell (d r) (point r)}
          (hm _ _) (fun l => mask (d r) l (cell (d r) (point r)))
          (v44PrivateColumn φ ε) hΦ z k).1 i hn)
      exact hbirth (d r) k (cell (d r) (point r)) i hmask
        (href (d r) (rdepth r) (hj r).2.1 x (point r) hx)
  exact v101_attempt_stage_rows μ R hR u hu hsub birth Ψ B c e actual g τ a D hD F hc hr
    (k+1) N hcard hcap' hzero hsmall hrow hlocal hactual hanchor

end OpenAI086

/-! V111.1: join the actual restart packing and actual row estimates.
All declarations below are uncompiled source candidates. -/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Stop at the first cell belonging to a different size segment. -/
def v1111Terminal {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (s : ℕ) (d : ℕ) (c : C) : Prop :=
  ∃ x, cell d x = c ∧ v46RootDepth (fun i => avg i (cell i x)) d ≠ s

theorem v1111_terminal_iff {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (s d : ℕ) (x : Ω)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y) :
    v1111Terminal cell avg s d (cell d x) ↔
      v46RootDepth (fun i => avg i (cell i x)) d ≠ s := by
  constructor
  · rintro ⟨y,hy,hn⟩
    rw [← (v46_spatial_stopping_cell cell avg href d y x hy).1]
    exact hn
  · intro h
    exact ⟨x,rfl,h⟩

/-- The last-root index is itself a selected root. -/
theorem v1111_root_idempotent (a : ℕ → ℝ) (n : ℕ) :
    v46RootDepth a (v46RootDepth a n) = v46RootDepth a n := by
  induction n with
  | zero => simp [v46RootDepth]
  | succ n ih =>
    by_cases h : 2*a (v46RootDepth a n) < a (n+1)
    · have hs : v46RootDepth a (n+1) = n+1 := by simp [v46RootDepth,h]
      simp only [hs]
    · simpa only [v46RootDepth,if_neg h] using ih

/-- Every ancestor between a retained row and its size root is retained. -/
theorem v1111_retained_nonterminal {Ω C : Type*} (cell : ℕ → Ω → C)
    (avg : ℕ → C → ℝ) (s r : ℕ) (x : Ω)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hroot : v46RootDepth (fun i => avg i (cell i x)) r = s) :
    ∀ d, s ≤ d → d ≤ r → ¬ v1111Terminal cell avg s d (cell d x) := by
  intro d hd hr
  rw [v1111_terminal_iff cell avg s d x href]
  have hfix := v1111_root_idempotent (fun i => avg i (cell i x)) r
  rw [hroot] at hfix
  have hlo := v1091_root_monotone (fun i => avg i (cell i x)) hd
  have hhi := v1091_root_monotone (fun i => avg i (cell i x)) hr
  rw [hfix] at hlo
  rw [hroot] at hhi
  intro hn
  exact hn (le_antisymm hhi hlo)

/-- Equality of the first-layer refits propagates through the entire
ordered product; no commutation of the subsequent layers is needed. -/
theorem v1111_first_layer_product {Ω H I : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    (μ : Measure Ω) (F : ℕ → I → Lp H 2 μ) (g z : Lp H 2 μ)
    (h : v44Projection (F 0) g = v44Projection (F 0) z) (k : ℕ) :
    v1101LocalProduct F g (k+1) = v1101LocalProduct F z (k+1) := by
  induction k with
  | zero => simpa [v1101LocalProduct] using h
  | succ k ih => simp only [v1101LocalProduct,ih]

theorem v1111_zero_cap {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure Ω)
    (g : Lp H 2 μ) (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ 0) : g = 0 := by
  apply Lp.ext
  have he : (fun x => (0 : Lp H 2 μ) x) =ᵐ[μ] (fun _ => (0 : H)) := Lp.coeFn_zero
  filter_upwards [h,he] with x hx hz
  rw [hz]
  exact norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))

/-- For an owned row the T-th stage is strictly deeper than the row.
The full stage bound is needed by v111_actual_attempt_rows. -/
theorem v1111_owned_stage_after {Ω C X : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] [NormedAddCommGroup X]
    (K : Set Ω) (cell : ℕ → Ω → C) (coeff : ℕ → C → X)
    (terminal : ℕ → C → Prop) (b : ℝ) (L s T r : ℕ)
    (hs : s ≤ r) (hr : r < L) (hT : 0 < T) (hb : 0 ≤ b)
    (x : Ω) (hx : x ∈ K)
    (hterminal : ∀ d, s ≤ d → d ≤ r → ¬ terminal d (cell d x)) :
    ∃ i : Fin (L+1) × (Fin (L+1) × C),
      x ∈ v111AttemptPiece K cell coeff terminal b L s T i.1.val i.2 ∧
      i.2.1.val ≤ r ∧ r < v110StageDepth cell coeff terminal b L i.2.1.val x T := by
  obtain ⟨j,p,hp,hd,i,hi,hlo,hhi,_⟩ := v111_owned_row_last_anchor K cell coeff terminal b L s T r hs hr hT hb x hx hterminal
  have hmono : Monotone (fun k => v110StageDepth cell coeff terminal b L p.1.val x k) := by
    apply monotone_nat_of_le_succ
    intro k
    exact v110_stage_ge cell coeff terminal b L p.1.val x k
  exact ⟨(j,p),hp,hd,hhi.trans_le (hmono (by omega : i.val+1 ≤ T))⟩

/-- Positive-average segment: use actual deepest owners to partition the
rows, derive both packing budgets from the same coefficient field, and
apply the per-attempt bound on each owner subtype. No local row-energy
or global packing premise is supplied. -/
theorem v1111_actual_segment_rows {Ω C Row : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : Set Ω) (hK : MeasurableSet K)
    (cell : ℕ → Ω → C) (hm : ∀ d c, MeasurableSet {x | cell d x = c})
    (mask : ℕ → ℕ → C → Finset (Fin n)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hΦ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (birth : Fin n → Set Ω) (hb : ∀ i, MeasurableSet (birth i))
    (hbirth : ∀ d l c i, i ∈ mask d l c → {x | cell d x = c} ⊆ birth i)
    (g : Lp (V44Value n) 2 μ) (k : ℕ) (terminal : ℕ → C → Prop)
    (D a : ℝ) (hD : 2 ≤ D) (ha : 0 < a)
    (hε : ∀ i, 1/D ≤ ε i) (hgcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*a)
    (L s T : ℕ) (hs : s ≤ L) (hT : 0 < T)
    (href : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y)
    (hinherit : ∀ i j, i ≤ j → ∀ layer x, mask i layer (cell i x) ⊆ mask j layer (cell j x))
    (hKcell : ∀ x ∈ K, ∀ d ≥ s, {y | cell d y = cell d x} ⊆ K)
    (hpos : ∀ x ∈ K, ∀ d, μ {y | cell d y = cell d x} ≠ 0)
    (rdepth : Row → ℕ) (point : Row → Ω)
    (hdepth : ∀ r, s ≤ rdepth r ∧ rdepth r < L)
    (hpoint : ∀ r, point r ∈ K)
    (hterminal : ∀ r d, s ≤ d → d ≤ rdepth r → ¬ terminal d (cell d (point r)))
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hrow : ∀ z, (∑ r, ‖B r z‖^2) ≤ ‖z‖^2)
    (hlocal : ∀ r z, B r (v23RestrictL2 μ {x | cell (rdepth r) x = cell (rdepth r) (point r)}
      (hm _ _) z) = B r z)
    (hcard : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcap : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (hhalf : ((k+1:ℕ):ℝ)^2*(v20PaperL T)^(2*k)*(4*D^5)^2/
      ((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) ≤ 1/2) :
    (∑ r, ‖B r (v1101LocalProduct (v1101LocalColumns μ
      {x | cell (rdepth r) x = cell (rdepth r) (point r)} (hm _ _)
      (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
      (v44PrivateColumn φ ε) hΦ) g (k+1))‖^2) ≤
      4*(v20PaperL T)^(2*(k+1))*‖g‖^2+4*(D⁻¹)^20*D^3*(a^2*(μ K).toReal) := by
  classical
  let τ : ℝ := (D⁻¹)^10
  have hDp : 0 < D := by linarith
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let coeff := v1101ActualCoeff μ cell hm mask φ ε hΦ g k
  let I := Fin (L+1) × (Fin (L+1) × C)
  let R := fun i : I => v111AttemptPiece K cell coeff terminal (τ*a) L s T i.1.val i.2
  let cost := fun r : Row => ‖B r (v1101LocalProduct (v1101LocalColumns μ
      {x | cell (rdepth r) x = cell (rdepth r) (point r)} (hm _ _)
      (fun l => mask (rdepth r) l (cell (rdepth r) (point r)))
      (v44PrivateColumn φ ε) hΦ) g (k+1))‖^2
  have hex (r : Row) := v1111_owned_stage_after K cell coeff terminal (τ*a) L s T (rdepth r)
    (hdepth r).1 (hdepth r).2 hT (by positivity) (point r) (hpoint r) (hterminal r)
  let owner : Row → I := fun r => Classical.choose (hex r)
  have ho (r : Row) := Classical.choose_spec (hex r)
  obtain ⟨hM,hE⟩ := v111_actual_segment_packing μ K hK cell hm mask φ ε hΦ g k terminal
    D a τ hDp ha hτ hε hgcap L s T hs hT href hinherit hKcell hpos hhalf
  have hmass : (∑ j : Fin (L+1), ∑ p : Fin (L+1) × C,
      (μ (v111AttemptPiece K cell coeff terminal (τ*a) L s T j.val p)).toReal) ≤ 2*(μ K).toReal := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hM
  have henergy : (∑ j : Fin (L+1), ∑ p : Fin (L+1) × C,
      ∫ x in v111AttemptPiece K cell coeff terminal (τ*a) L s T j.val p, ‖g x‖^2 ∂μ) ≤ 2*‖g‖^2 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hE
  have hrows (i : I) : (∑ r ∈ Finset.univ.filter (fun r => owner r = i), cost r) ≤
      2*(v20PaperL T)^(2*(k+1))*(∫ x in R i, ‖g x‖^2 ∂μ)+
      2*(D⁻¹)^20*D^3*(a^2*(μ (R i)).toReal) := by
    let S := {r : Row // owner r = i}
    have hRi := v111_attempt_piece_measurable K hK cell coeff terminal (τ*a) L s T i.1.val i.2 href hm
    have hmem (r : S) : point r.val ∈ R i := by
      have h := (ho r.val).1
      change point r.val ∈ R (owner r.val) at h
      rwa [r.property] at h
    have hd (r : S) : i.2.1.val ≤ rdepth r.val := by
      have h := (ho r.val).2.1
      change (owner r.val).2.1.val ≤ rdepth r.val at h
      rwa [r.property] at h
    have hsub (r : S) : {x | cell (rdepth r.val) x = cell (rdepth r.val) (point r.val)} ⊆ R i :=
      v111_descendant_in_piece K cell coeff terminal (τ*a) L s T i.1.val i.2 href hKcell hs
        (point r.val) (hmem r) (rdepth r.val) (hd r)
    let coeff' := v1101ActualCoeff μ cell hm mask φ ε hΦ (v23RestrictL2 μ (R i) hRi g) k
    have hafter (r : S) : rdepth r.val < v110StageDepth cell coeff' terminal (τ*a) L i.2.1.val (point r.val) T := by
      have h := (ho r.val).2.2
      change rdepth r.val < v110StageDepth cell coeff terminal (τ*a) L (owner r.val).2.1.val (point r.val) T at h
      rw [r.property] at h
      have heq (d : ℕ) (hd' : i.2.1.val ≤ d) : coeff d (cell d (point r.val)) = coeff' d (cell d (point r.val)) := by
        have hsub' := v111_descendant_in_piece K cell coeff terminal (τ*a) L s T i.1.val i.2 href hKcell hs
          (point r.val) (hmem r) d hd'
        have hne (v : Fin n) : ε v ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 1/D) (hε v))
        unfold coeff coeff' v1101ActualCoeff
        exact (congrArg (WithLp.toLp 2) (v1101_coeff_root_invariant μ _ (R i) (hm _ _) hRi
          hsub' (hpos _ (hpoint r.val) d) (fun l => mask d l (cell d (point r.val))) φ ε hne hΦ g k)).symm
      rw [← v111_stage_coeff_congr cell coeff coeff' terminal (τ*a) L i.2.1.val (point r.val) heq T]
      exact h
    have hB (z : Lp (V44Value n) 2 μ) : (∑ r : S, ‖B r.val z‖^2) ≤ ‖z‖^2 :=
      v111_subfamily_bessel (fun r x => B r x) hrow (fun r => owner r = i) z
    have h := v111_actual_attempt_rows μ (R i) hRi cell hm mask φ ε hΦ birth hb hbirth g k terminal
      D a τ (by linarith) (by positivity) L i.2.1.val T (Nat.le_of_lt_succ i.2.1.isLt) hT href hinherit
      (fun r : S => rdepth r.val) (fun r : S => point r.val) hd hsub
      (fun r : S => B r.val) hB (fun r z => hlocal r.val z) hcard hcap hafter
    change (∑ r : S, cost r.val) ≤ _ at h
    rw [v111_restrict_energy μ (R i) hRi g] at h
    have hsum : (∑ r : S, cost r.val) = ∑ r ∈ Finset.univ.filter (fun r => owner r = i), cost r := by
      rw [← Finset.sum_subtype]
      simp
    rw [← hsum]
    calc
      _ ≤ 2*(v20PaperL T)^(2*(k+1))*(∫ x in R i, ‖g x‖^2 ∂μ)+2*τ^2*a^2*D^3*(μ (R i)).toReal := h
      _ = _ := by dsimp [τ]; ring
  exact v111_segment_rows_of_packing μ K cell coeff terminal (τ*a) L s T g owner cost D a
    ((v20PaperL T)^(2*(k+1))) hD (by positivity) hmass henergy hrows

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The actual stopping average budget expressed as a sum over root
cells, rather than a sum over points or an assumed global budget. -/
theorem v1111_selected_average_budget {Ω Q C H : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q}) (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp H 2 μ) :
    let cell := fun d x => ancestor d (leaf x)
    let a := v1092Mean μ leaf ancestor z
    (∑ j : Fin (N+1), ∑ c : C, if ∃ x, cell j.val x = c ∧
      v47SizeStop (fun k => a k (cell k x)) j.val then
        (a j.val c)^2*(μ {x | cell j.val x = c}).toReal else 0) ≤ (16/3)*‖z‖^2 := by
  classical
  dsimp only
  let cell := fun d x => ancestor d (leaf x)
  let a := v1092Mean μ leaf ancestor z
  let f := fun (j : Fin (N+1)) (c : C) => if ∃ x, cell j.val x = c ∧
    v47SizeStop (fun k => a k (cell k x)) j.val then (a j.val c)^2 else 0
  have he (j : Fin (N+1)) (x : Ω) : f j (cell j.val x) =
      if v47SizeStop (fun k => a k (cell k x)) j.val then (a j.val (cell j.val x))^2 else 0 := by
    have hiff : (∃ y, cell j.val y = cell j.val x ∧ v47SizeStop (fun k => a k (cell k y)) j.val) ↔
        v47SizeStop (fun k => a k (cell k x)) j.val := by
      constructor
      · rintro ⟨y,hy,hs⟩
        apply (v1091_stop_prefix_congr _ _ j.val ?_).mp hs
        intro k hk
        rw [show cell k y = cell k x from href k j.val hk (leaf y) (leaf x) hy]
      · intro h; exact ⟨x,rfl,h⟩
    simp only [f,hiff]
  have hfi (j : Fin (N+1)) : Integrable (fun x => f j (cell j.val x)) μ := by
    have heq : (fun x => f j (cell j.val x)) = fun x =>
        ∑ c : C, ({y | cell j.val y = c} : Set Ω).indicator (fun _ => f j c) x := by
      funext x
      rw [Finset.sum_eq_single (cell j.val x)]
      · simp
      · intro c _ hc; exact Set.indicator_of_notMem (by simpa [eq_comm] using hc) _
      · simp
    rw [heq]
    exact integrable_finset_sum _ (fun c _ => (integrable_const _).indicator
      (v1092_cell_measurable leaf hm ancestor j.val c))
  have hpoint (x : Ω) : (∑ j : Fin (N+1), f j (cell j.val x)) =
      ((v46PathAverages (fun k => a k (cell k x)) N).map (fun t => t^2)).sum := by
    simp only [he]
    rw [Fin.sum_univ_eq_sum_range]
    exact (v47_stopping_cost_identity (fun k => a k (cell k x)) N).symm
  have h := v47_measured_stopping_budget μ leaf hm ancestor href (fun x => ‖z x‖)
    ((Lp.memLp z).integrable (by norm_num)).norm
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp z).1).mp (Lp.memLp z)) (fun _ => norm_nonneg _) N
  change (∫ x, ((v46PathAverages (fun k => a k (cell k x)) N).map (fun t => t^2)).sum ∂μ) ≤ _ at h
  simp_rw [← hpoint] at h
  rw [integral_finset_sum _ (fun j _ => hfi j), ← v98_L2_norm_sq_integral μ z] at h
  have hcell (j : Fin (N+1)) := v47_integral_cell_constant μ (cell j.val)
    (v1092_cell_measurable leaf hm ancestor j.val) (f j)
  simp_rw [hcell] at h
  calc
    _ = ∑ j : Fin (N+1), ∑ c : C, (μ {x | cell j.val x = c}).toReal*f j c := by
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro c _
      dsimp [f]; split_ifs <;> simp [mul_comm]
    _ ≤ _ := h

/-- Connect an actual selected size root and its cut refits to the
original input. The zero-average case has zero product by moment
preservation, so the restart algorithm is used only for positive roots. -/
theorem v1111_selected_segment_rows {Ω Q C Row : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp (V44Value n) 2 μ)
    (hhalf : ∀ k < N+1, ∀ x : Ω,
      (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal =
      2*(μ {y | ancestor (k+1) (leaf y) = ancestor (k+1) (leaf x)}).toReal)
    (mask : ℕ → ℕ → C → Finset (Fin n)) (birth : Fin n → Set Ω)
    (hb : ∀ i, MeasurableSet (birth i)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d l c i, i ∈ mask d l c → {x | ancestor d (leaf x) = c} ⊆ birth i)
    (hinherit : ∀ i j, i ≤ j → ∀ (l : ℕ) (x : Ω), mask i l (ancestor i (leaf x)) ⊆ mask j l (ancestor j (leaf x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (s : Fin (N+1)) (c : C) (k T : ℕ) (hT : 0 < T)
    (hcut : ((k+1:ℕ):ℝ)^2*(v20PaperL T)^(2*k)*(4*D^5)^2/((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) ≤ 1/2)
    (rdepth : Row → Fin (N+1)) (point : Row → Ω)
    (hroot : ∃ x, ancestor s.val (leaf x) = c ∧ v47SizeStop
      (fun d => v1092Mean μ leaf ancestor z d (ancestor d (leaf x))) s.val)
    (howner : ∀ r, ancestor s.val (leaf (point r)) = c ∧
      v46RootDepth (fun d => v1092Mean μ leaf ancestor z d (ancestor d (leaf (point r)))) (rdepth r).val = s.val)
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ w, (∑ r, ‖B r w‖^2) ≤ ‖w‖^2)
    (hlocal : ∀ r w, B r (v23RestrictL2 μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (v1092_cell_measurable leaf hm ancestor _ _) w) = B r w) :
    (∑ r, ‖B r (v1101LocalProduct (v1101LocalColumns μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (v1092_cell_measurable leaf hm ancestor _ _)
      (fun l => mask (rdepth r).val l (ancestor (rdepth r).val (leaf (point r))))
      (v44PrivateColumn φ ε) hφ) z (k+1))‖^2) ≤
      4*(v20PaperL T)^(2*(k+1))*‖v1092RootPiece μ N leaf hm ancestor z (fun d c => mask d 0 c) φ ε hφ s c‖^2 +
      4*(D⁻¹)^20*D^3*((v1092Mean μ leaf ancestor z s.val c)^2*(μ {x | ancestor s.val (leaf x) = c}).toReal) := by
  classical
  let cell := fun d x => ancestor d (leaf x)
  let avg := v1092Mean μ leaf ancestor z
  let K := {x | cell s.val x = c}
  let meas := v1092_cell_measurable leaf hm ancestor
  have rf : ∀ i j, i ≤ j → ∀ x y, cell j x = cell j y → cell i x = cell i y :=
    fun i j hij x y h => href i j hij (leaf x) (leaf y) h
  let g := v1092RootPiece μ N leaf hm ancestor z (fun d c => mask d 0 c) φ ε hφ s c
  have hh := v1092_root_representative μ leaf hm hpos ancestor href s.val (N-s.val) c z
    (fun d hd x => hhalf d (by have hs := s.isLt; omega) x)
    (fun d c => mask d 0 c) birth φ ε hφ D hD hε (fun d c i hi => hbirth d 0 c i hi) hpath hcol hroot
  have hg : g = v109Representative μ (v1092CutSet cell avg s.val (N-s.val) c)
      (v1092RowSet cell avg s.val (N-s.val) c) (fun r => mask r.val.1.val 0 r.val.2)
      (v44PrivateColumn φ ε) (fun p => meas _ _) hφ z := by
    dsimp [g,v1092RootPiece]; rw [if_pos hroot]
  have hcap : ∀ᵐ x ∂μ, ‖g x‖ ≤ 4*D^5*avg s.val c := by rw [hg]; exact hh.2.2.1
  have hfirst (r : Row) : let F := v1101LocalColumns μ
      {x | cell (rdepth r).val x = cell (rdepth r).val (point r)} (meas _ _)
      (fun l => mask (rdepth r).val l (cell (rdepth r).val (point r))) (v44PrivateColumn φ ε) hφ
      v1101LocalProduct F g (k+1) = v1101LocalProduct F z (k+1) := by
    dsimp only
    apply v1111_first_layer_product μ _ g z
    let rr : V1092RowIndex cell avg s.val (N-s.val) c :=
      ⟨(⟨(rdepth r).val, by have hs := s.isLt; have hr := (rdepth r).isLt; omega⟩,
        cell (rdepth r).val (point r)), ⟨point r,(howner r).1,rfl,(howner r).2⟩⟩
    rw [hg]
    exact hh.2.2.2 rr
  simp_rw [← hfirst]
  have ha : 0 ≤ avg s.val c := by
    rw [v1092_mean_eq μ leaf hm hpos ancestor z]
    exact div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) ENNReal.toReal_nonneg
  by_cases hzero : avg s.val c = 0
  · have hz : g = 0 := v1111_zero_cap μ g (by simpa [hzero] using hcap)
    have hp (F : ℕ → Fin n → Lp (V44Value n) 2 μ) : ∀ j, v1101LocalProduct F 0 j = 0 := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => simp [v1101LocalProduct,ih]
    simp [hz, hp, hzero]
  · have hpositive : 0 < avg s.val c := lt_of_le_of_ne ha (Ne.symm hzero)
    exact v1111_actual_segment_rows μ K (meas _ _) cell meas mask φ ε hφ birth hb hbirth g k
      (v1111Terminal cell avg s.val) D (avg s.val c) hD hpositive hε hcap (N+1) s.val T (by omega) hT
      rf hinherit (fun x hx d hd y hy => (rf s.val d hd y x hy).trans hx)
      (fun x _ d => by intro he; have hh := v1092_cell_mass_pos μ leaf hpos ancestor d x; simp [he] at hh)
      (fun r => (rdepth r).val) point
      (fun r => ⟨by rw [← (howner r).2]; exact v46_root_depth_le _ _,(rdepth r).isLt⟩)
      (fun r => (howner r).1) (fun r => v1111_retained_nonterminal cell avg s.val _ (point r) rf (howner r).2)
      B hB hlocal hpath hcol hcut

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Global squared estimate on a balanced measured dyadic tree. Every
row is assigned by the actual last-root rule. The representatives,
owner partitions and both global budgets are constructed, not supplied.
The numerical half-contraction condition is still explicit. -/
theorem v1111_measured_compression {Ω Q C Row : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp (V44Value n) 2 μ)
    (hhalf : ∀ k < N+1, ∀ x : Ω,
      (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal =
      2*(μ {y | ancestor (k+1) (leaf y) = ancestor (k+1) (leaf x)}).toReal)
    (mask : ℕ → ℕ → C → Finset (Fin n)) (birth : Fin n → Set Ω)
    (hb : ∀ i, MeasurableSet (birth i)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d l c i, i ∈ mask d l c → {x | ancestor d (leaf x) = c} ⊆ birth i)
    (hinherit : ∀ i j, i ≤ j → ∀ (l : ℕ) (x : Ω), mask i l (ancestor i (leaf x)) ⊆ mask j l (ancestor j (leaf x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (k T : ℕ) (hT : 0 < T)
    (hcut : ((k+1:ℕ):ℝ)^2*(v20PaperL T)^(2*k)*(4*D^5)^2/((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) ≤ 1/2)
    (rdepth : Row → Fin (N+1)) (point : Row → Ω)
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ w, (∑ r, ‖B r w‖^2) ≤ ‖w‖^2)
    (hlocal : ∀ r w, B r (v23RestrictL2 μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (v1092_cell_measurable leaf hm ancestor _ _) w) = B r w) :
    (∑ r, ‖B r (v1101LocalProduct (v1101LocalColumns μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (v1092_cell_measurable leaf hm ancestor _ _)
      (fun l => mask (rdepth r).val l (ancestor (rdepth r).val (leaf (point r))))
      (v44PrivateColumn φ ε) hφ) z (k+1))‖^2) ≤
      (4*(v20PaperL T)^(2*(k+1))*(8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17)*‖z‖^2 := by
  classical
  let cell := fun d x => ancestor d (leaf x)
  let avg := v1092Mean μ leaf ancestor z
  let I := Fin (N+1) × C
  let dep := fun r : Row => v46RootDepth (fun d => avg d (cell d (point r))) (rdepth r).val
  let owner : Row → I := fun r => (⟨dep r, lt_of_le_of_lt (v46_root_depth_le _ _) (rdepth r).isLt⟩,
    cell (dep r) (point r))
  let selected := fun i : I => ∃ x, cell i.1.val x = i.2 ∧ v47SizeStop (fun d => avg d (cell d x)) i.1.val
  let rep := fun i : I => ‖v1092RootPiece μ N leaf hm ancestor z (fun d c => mask d 0 c) φ ε hφ i.1 i.2‖^2
  let mass := fun i : I => if selected i then (avg i.1.val i.2)^2*(μ {x | cell i.1.val x = i.2}).toReal else 0
  let cost := fun r : Row => ‖B r (v1101LocalProduct (v1101LocalColumns μ
      {x | cell (rdepth r).val x = cell (rdepth r).val (point r)}
      (v1092_cell_measurable leaf hm ancestor _ _)
      (fun l => mask (rdepth r).val l (cell (rdepth r).val (point r)))
      (v44PrivateColumn φ ε) hφ) z (k+1))‖^2
  let rows := fun i : I => ∑ r ∈ Finset.univ.filter (fun r => owner r = i), cost r
  have hsel (r : Row) : selected (owner r) := by
    refine ⟨point r,rfl,?_⟩
    apply (v1091_stop_iff_root _ _).mpr
    exact v1111_root_idempotent _ _
  have hrep : (∑ i : I, rep i) ≤ (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*‖z‖^2 := by
    simpa only [Fintype.sum_prod_type,rep,I] using v1092_root_energy μ N leaf hm hpos ancestor href z hhalf
      (fun d c => mask d 0 c) birth φ ε hφ D hD hε (fun d c i hi => hbirth d 0 c i hi) hpath hcol
  have hmass : (∑ i : I, mass i) ≤ (16/3)*‖z‖^2 := by
    simpa only [Fintype.sum_prod_type,mass,selected,avg,cell,I] using
      v1111_selected_average_budget μ N leaf hm ancestor href z
  have hrows (i : I) : rows i ≤ 4*(v20PaperL T)^(2*(k+1))*rep i+4*(D⁻¹)^20*D^3*mass i := by
    by_cases hs : selected i
    · let S := {r : Row // owner r = i}
      have ho (r : S) : cell i.1.val (point r.val) = i.2 ∧ dep r.val = i.1.val := by
        have h1 := congrArg (fun p : I => p.1.val) r.property
        have h2 := congrArg Prod.snd r.property
        change dep r.val = i.1.val at h1
        change cell (dep r.val) (point r.val) = i.2 at h2
        exact ⟨by rw [← h1]; exact h2,h1⟩
      have hh := v1111_selected_segment_rows μ N leaf hm hpos ancestor href z hhalf mask birth hb φ ε hφ
        D hD hε hbirth hinherit hpath hcol i.1 i.2 k T hT hcut
        (fun r : S => rdepth r.val) (fun r : S => point r.val) hs ho
        (fun r : S => B r.val) (fun w => v111_subfamily_bessel (fun r w => B r w) hB (fun r => owner r = i) w)
        (fun r w => hlocal r.val w)
      change (∑ r : S, cost r.val) ≤ _ at hh
      have he : (∑ r : S, cost r.val) = rows i := by
        dsimp [rows]; rw [← Finset.sum_subtype]; simp
      rw [he] at hh
      simpa only [rep,mass,if_pos hs] using hh
    · have he : Finset.univ.filter (fun r : Row => owner r = i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        have hh := hsel r
        rw [(Finset.mem_filter.mp hr).2] at hh
        exact hs hh
      dsimp [rows]; rw [he,Finset.sum_empty]
      dsimp [mass]; rw [if_neg hs]
      dsimp [rep]; positivity
  have h := v111_global_square_bound rows rep mass D ((v20PaperL T)^(2*(k+1))) ‖z‖ hD
    (by positivity) hrep hmass hrows
  change (∑ r, cost r) ≤ _
  rw [← v46_sum_by_owner owner cost]
  exact h

/-- A dyadic cutoff has an explicit logarithmic envelope. This avoids
assuming L_T itself when an exponent bound is known. -/
theorem v1111_power_two_envelope (p : ℕ) : v20PaperL (2^p) ≤ (p:ℝ)+2 := by
  have h : 2^p+1 ≤ (2:ℕ)^(p+1) := by
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^p := by positivity
    omega
  have hh := v20_clog_minimal (2^p) (p+1) h
  unfold v20PaperL
  have hr : (Nat.clog 2 (2^p+1) : ℝ) ≤ (p:ℝ)+1 := by exact_mod_cast hh
  linarith

end OpenAI086

namespace OpenAI086
open scoped BigOperators

/-- A concrete dyadic restart horizon, enlarged at most logarithmically
in the exponent relative to the paper's choice. The binary envelope
and the half-contraction condition are derived from D and m alone. -/
theorem v1111_exists_cutoff (D : ℝ) (m : ℕ) (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ∃ T : ℕ, 0 < T ∧
      (m:ℝ)^2*(v20PaperL T)^(2*(m-1))*(4*D^5)^2/
        ((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) ≤ 1/2 ∧
      v20PaperL T ≤ 128*((m:ℝ)+1)^2*
        (Real.log (2*D*((m:ℝ)+1))/Real.log 2+1)+2 := by
  let b : ℝ := 2*D*((m:ℝ)+1)
  let e := v48RestartExponent m
  let q := Nat.ceil (Real.log b/Real.log 2)
  let p := e*q
  let T : ℕ := 2^p
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hb : 8 ≤ b := by dsimp [b]; nlinarith
  have hb0 : 0 < b := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ Real.log b/Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) h2.le
  have hqlo : Real.log b/Real.log 2 ≤ (q:ℝ) := Nat.le_ceil _
  have hqhi : (q:ℝ) ≤ Real.log b/Real.log 2+1 := by
    have h : (q:ℝ) < Real.log b/Real.log 2+1 := by
      dsimp [q]
      first | exact Nat.ceil_lt_add_one hlog | exact Nat.ceil_lt_add_one _ | exact?
    exact h.le
  have h2lower : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (1/2:ℝ) by norm_num)
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),Real.log_one] at hh
    linarith
  have hlog8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  have hlogb : Real.log b ≤ 3*Real.log 2+b/8-1 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < b/8 by positivity)
    rw [Real.log_div hb0.ne' (by norm_num : (8:ℝ) ≠ 0),hlog8] at hh
    linarith
  have hqsmall : (q:ℝ) ≤ b/2 := by
    have hh : Real.log b/Real.log 2 ≤ b/2-1 := by
      apply (div_le_iff₀ h2).2
      have hx := mul_nonneg (show 0 ≤ b/2-4 by linarith) (show 0 ≤ Real.log 2-1/2 by linarith)
      nlinarith [hlogb]
    linarith
  have hbpow : b ≤ (2:ℝ)^q := by
    apply (Real.log_le_log_iff hb0 (by positivity : 0 < (2:ℝ)^q)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ h2).mp hqlo
  have hcut : b^e ≤ (T:ℝ) := by
    calc
      _ ≤ ((2:ℝ)^q)^e := pow_le_pow_left₀ hb0.le hbpow e
      _ = (T:ℝ) := by simp [T,p,pow_mul,Nat.mul_comm]
  have he : (e:ℝ) = 128*((m:ℝ)+1)^2 := by simp [e,v48RestartExponent]
  have hmB : (m:ℝ)+1 ≤ b/4 := by dsimp [b]; nlinarith
  have heB : (e:ℝ) ≤ 8*b^2 := by
    rw [he]
    have hh := pow_le_pow_left₀ (show 0 ≤ (m:ℝ)+1 by positivity) hmB 2
    nlinarith
  have hpB : (p:ℝ)+2 ≤ b^4 := by
    have hh : (p:ℝ) ≤ 4*b^3 := by
      change ((e*q:ℕ):ℝ) ≤ _
      rw [Nat.cast_mul]
      calc
        _ ≤ (8*b^2)*(b/2) := mul_le_mul heB hqsmall (by positivity) (by positivity)
        _ = _ := by ring
    have hcube : (512:ℝ) ≤ b^3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hb 3
      norm_num at h; exact h
    have hh' := mul_nonneg (show 0 ≤ b-8 by linarith) (pow_nonneg hb0.le 3)
    nlinarith
  have hL := v1111_power_two_envelope p
  have hL1 : 1 ≤ v20PaperL T := by
    unfold v20PaperL
    have h : (0:ℝ) ≤ Nat.clog 2 (T+1) := by positivity
    linarith
  have hTp : 0 < T := by dsimp [T]; positivity
  have hhalf := v1101_restart_factor_half D (v20PaperL T) m T hD hm hTp hL1
    (hL.trans hpB) hcut
  refine ⟨T,hTp,hhalf.le,?_⟩
  calc
    _ ≤ (p:ℝ)+2 := hL
    _ ≤ _ := by
      change ((e*q:ℕ):ℝ)+2 ≤ _
      rw [Nat.cast_mul,he]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hqhi (by positivity)) _

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Actual measured-tree compression, with no independent cutoff hypothesis.
The displayed explicit square constant retains logarithmic dependence. -/
theorem v1111_measured_log_compression {Ω Q C Row : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (leaf : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | leaf x = q})
    (hpos : ∀ q, 0 < (μ {x | leaf x = q}).toReal)
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (z : Lp (V44Value n) 2 μ)
    (hhalf : ∀ k < N+1, ∀ x : Ω,
      (μ {y | ancestor k (leaf y) = ancestor k (leaf x)}).toReal =
      2*(μ {y | ancestor (k+1) (leaf y) = ancestor (k+1) (leaf x)}).toReal)
    (mask : ℕ → ℕ → C → Finset (Fin n)) (birth : Fin n → Set Ω)
    (hb : ∀ i, MeasurableSet (birth i)) (φ : Ω → Fin n → ℂ) (ε : Fin n → ℝ)
    (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d l c i, i ∈ mask d l c → {x | ancestor d (leaf x) = c} ⊆ birth i)
    (hinherit : ∀ i j, i ≤ j → ∀ (l : ℕ) (x : Ω), mask i l (ancestor i (leaf x)) ⊆ mask j l (ancestor j (leaf x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (k : ℕ)
    (rdepth : Row → Fin (N+1)) (point : Row → Ω)
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ w, (∑ r, ‖B r w‖^2) ≤ ‖w‖^2)
    (hlocal : ∀ r w, B r (v23RestrictL2 μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (v1092_cell_measurable leaf hm ancestor _ _) w) = B r w) :
    (∑ r, ‖B r (v1101LocalProduct (v1101LocalColumns μ
      {x | ancestor (rdepth r).val (leaf x) = ancestor (rdepth r).val (leaf (point r))}
      (v1092_cell_measurable leaf hm ancestor _ _)
      (fun l => mask (rdepth r).val l (ancestor (rdepth r).val (leaf (point r))))
      (v44PrivateColumn φ ε) hφ) z (k+1))‖^2) ≤
      (4*(128*((k:ℝ)+2)^2*(Real.log (2*D*((k:ℝ)+2))/Real.log 2+1)+2)^(2*(k+1))*
        (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17)*‖z‖^2 := by
  obtain ⟨T,hT,hcut,hL⟩ := v1111_exists_cutoff D (k+1) hD (by omega)
  have hcut' : ((k+1:ℕ):ℝ)^2*(v20PaperL T)^(2*k)*(4*D^5)^2/
      ((T:ℝ)*(D⁻¹*(D⁻¹)^10)^2) ≤ 1/2 := by simpa using hcut
  have hL' : v20PaperL T ≤ 128*((k:ℝ)+2)^2*
      (Real.log (2*D*((k:ℝ)+2))/Real.log 2+1)+2 := by
    push_cast at hL
    rw [show (k:ℝ)+1+1 = (k:ℝ)+2 by ring] at hL
    exact hL
  have hh := v1111_measured_compression μ N leaf hm hpos ancestor href z hhalf mask birth hb φ ε hφ
    D hD hε hbirth hinherit hpath hcol k T hT hcut' rdepth point B hB hlocal
  have hp := pow_le_pow_left₀ (show 0 ≤ v20PaperL T by unfold v20PaperL; positivity) hL' (2*(k+1))
  have hrep : 0 ≤ 8*D⁻¹^2+(3+7*Real.log D/Real.log 2) := by
    have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hrep) _

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Specialize the nonempty projection-product estimate to the genuine
Lebesgue dyadic subdivisions of an arbitrary half-open root interval.
The source still uses the finite global label type and the original
row Bessel/locality assumptions, not a bound on the total label count. -/
theorem v1111_real_log_compression {Row : Type*} [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (V44Value n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ) (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d j c i, i ∈ mask d j c →
      {x | v1092WordAncestor d (v1092RealLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ d e, d ≤ e → ∀ j x, mask d j (v1092WordAncestor d (v1092RealLeaf l w (N+1) x)) ⊆
      mask e j (v1092WordAncestor e (v1092RealLeaf l w (N+1) x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (k : ℕ) (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (v23RestrictL2 μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1))
        v1092WordAncestor _ _) g) = B r g) :
    (∑ r, ‖B r (v1101LocalProduct (v1101LocalColumns μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1)) v1092WordAncestor _ _)
      (fun j => mask (rdepth r).val j (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
      (v44PrivateColumn φ ε) hφ) z (k+1))‖^2) ≤
      (4*(128*((k:ℝ)+2)^2*(Real.log (2*D*((k:ℝ)+2))/Real.log 2+1)+2)^(2*(k+1))*
        (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17)*‖z‖^2 := by
  classical
  let J := Set.Ico l (l+w)
  let birth' : Fin n → Set ℝ := fun i => birth i ∪ Jᶜ
  have hJ : ∀ᵐ x ∂μ, x ∈ J := by rw [hμ]; exact ae_restrict_mem measurableSet_Ico
  have hb' (i : Fin n) : MeasurableSet (birth' i) := (hb i).union measurableSet_Ico.compl
  have hbsub (d j : ℕ) (c : Fin (N+1) → Bool) (i : Fin n) (hi : i ∈ mask d j c) :
      {x | v1092WordAncestor d (v1092RealLeaf l w (N+1) x) = c} ⊆ birth' i := by
    intro x hx
    by_cases hj : x ∈ J
    · exact Or.inl (hbirth d j c i hi ⟨hx,hj⟩)
    · exact Or.inr hj
  have hpath' : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth' i)).card : ℝ) ≤ D := by
    filter_upwards [hJ,hpath] with x hx hp
    have he : (Finset.univ.filter (fun i => x ∈ birth' i)) = (Finset.univ.filter (fun i => x ∈ birth i)) := by
      ext i; simp [birth',hx]
    rw [he]; exact hp
  have hcol' (i : Fin n) : ∀ᵐ x ∂μ, x ∈ birth' i → ‖v44PrivateColumn φ ε i x‖ ≤ D := by
    filter_upwards [hJ,hcol i] with x hx hc hi
    exact hc (by simpa [birth',hx] using hi)
  exact v1111_measured_log_compression μ N (v1092RealLeaf l w (N+1))
    (v1092_real_leaf_measurable l w hw (N+1))
    (fun q => by rw [hμ]; exact v1092_real_leaf_mass l w hw (N+1) q)
    v1092WordAncestor v1092_word_refines z
    (fun d hd x => by rw [hμ]; exact v1092_real_half_mass l w hw N d hd x)
    mask birth' hb' φ ε hφ D hD hε hbsub hinherit hpath' hcol' k rdepth point B hB hlocal

/-- Empty products require no stopping argument. -/
theorem v1111_empty_product {Ω H I Row : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I] [Fintype Row]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    (μ : Measure Ω) (F : Row → ℕ → I → Lp H 2 μ) (z : Lp H 2 μ)
    (B : (r : Row) → Lp H 2 μ → Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2) :
    (∑ r, ‖B r (v1101LocalProduct (F r) z 0)‖^2) ≤ ‖z‖^2 := by
  simpa only [v1101LocalProduct] using hB z

end OpenAI086

/-! V111.2: ordered complement expansion and Bochner averaging. The
projection-only theorem supplies the bounds for all reindexed pure words.
The dependence on the product length is kept explicit. The parenthesized
base in the original paper is raised to C(m+1); it is not a fixed polynomial prefactor. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators

section OrderedWords
variable {X Row : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Fintype Row] {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]

/-- Outermost layer first; the tail is applied first. -/
noncomputable def v1112PureWord (P : ℕ → X →L[ℂ] X) (z : X) : List ℕ → X
  | [] => z
  | i :: w => P i (v1112PureWord P z w)

noncomputable def v1112MixedWord (P : ℕ → X →L[ℂ] X) (z : X) : List (ℕ × Bool) → X
  | [] => z
  | (i,c) :: w =>
      if c then v1112MixedWord P z w - P i (v1112MixedWord P z w)
      else P i (v1112MixedWord P z w)

/-- A row-square triangle estimate with no dimension factor. -/
theorem v1112_row_sub (a b : (r : Row) → Y r) :
    (∑ r, ‖a r-b r‖^2) ≤ 2*(∑ r, ‖a r‖^2)+2*(∑ r, ‖b r‖^2) := by
  classical
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  -- Expand the right-hand sums pointwise.
  apply Finset.sum_le_sum
  intro r _
  have h := pow_le_pow_left₀ (norm_nonneg (a r-b r)) (norm_sub_le (a r) (b r)) 2
  exact h.trans (by nlinarith [sq_nonneg (‖a r‖-‖b r‖)])

/-- Expand complements without commuting the projections. The premise
bounds all pure words of length at most the original length with the
same row operators. The inductive step composes the *outer* row with
one projection, retaining the original order of the remaining word. -/
theorem v1112_mixed_of_pure (P : Row → ℕ → X →L[ℂ] X) (z : X)
    (B : (r : Row) → X →L[ℂ] Y r) (w : List (ℕ × Bool)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ u : List ℕ, u.length ≤ w.length →
      (∑ r, ‖B r (v1112PureWord (P r) z u)‖^2) ≤ K) :
    (∑ r, ‖B r (v1112MixedWord (P r) z w)‖^2) ≤ 4^w.length*K := by
  classical
  induction w generalizing B with
  | nil => simpa [v1112PureWord,v1112MixedWord] using h [] (by simp)
  | cons a w ih =>
    rcases a with ⟨i,c⟩
    let B' : (r : Row) → X →L[ℂ] Y r := fun r => (B r).comp (P r i)
    have h₀ : ∀ u : List ℕ, u.length ≤ w.length →
        (∑ r, ‖B r (v1112PureWord (P r) z u)‖^2) ≤ K :=
      fun u hu => h u (by simp; omega)
    have h₁ : ∀ u : List ℕ, u.length ≤ w.length →
        (∑ r, ‖B' r (v1112PureWord (P r) z u)‖^2) ≤ K := by
      intro u hu
      simpa [B',v1112PureWord,ContinuousLinearMap.comp_apply] using h (i::u) (by simp; omega)
    have e₀ := ih B h₀
    have e₁ := ih B' h₁
    have hp : 0 ≤ (4:ℝ)^w.length*K := by positivity
    cases c with
    | false =>
      simp only [v1112MixedWord, Bool.false_eq_true,if_false,List.length_cons,pow_succ]
      change (∑ r, ‖B' r (v1112MixedWord (P r) z w)‖^2) ≤ _
      exact e₁.trans (by nlinarith)
    | true =>
      simp only [v1112MixedWord,if_true,List.length_cons,pow_succ,map_sub]
      have ht := v1112_row_sub
        (fun r => B r (v1112MixedWord (P r) z w))
        (fun r => B' r (v1112MixedWord (P r) z w))
      apply ht.trans
      nlinarith
end OrderedWords

/-- Enumerate the word from its innermost layer, to match LocalProduct. -/
def v1112WordIndex : List ℕ → ℕ → ℕ
  | [], _ => 0
  | i::w, k => if k = w.length then i else v1112WordIndex w k

section LocalBridge
variable {Ω H I : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype I]

theorem v1112_prefix_congr {μ : Measure Ω} (F G : ℕ → I → Lp H 2 μ)
    (z : Lp H 2 μ) (m : ℕ) (h : ∀ k < m, F k = G k) :
    v1101LocalProduct F z m = v1101LocalProduct G z m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [v1101LocalProduct]
    rw [h m (by omega),ih (fun k hk => h k (by omega))]

theorem v1112_pure_local {μ : Measure Ω} (F : ℕ → I → Lp H 2 μ)
    (z : Lp H 2 μ) (w : List ℕ) :
    v1112PureWord (fun j => v44Projection (F j)) z w =
      v1101LocalProduct (fun k => F (v1112WordIndex w k)) z w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hindex : v1112WordIndex (i::w) w.length = i := by simp [v1112WordIndex]
    have ht : v1101LocalProduct (fun k => F (v1112WordIndex w k)) z w.length =
        v1101LocalProduct (fun k => F (v1112WordIndex (i::w) k)) z w.length := by
      apply v1112_prefix_congr
      intro k hk
      simp [v1112WordIndex,ne_of_lt hk]
    simp only [v1112PureWord,List.length_cons,v1101LocalProduct]
    rw [hindex,ih,ht]

end LocalBridge

/-- Actual V111.1 squared bound, including the harmless empty case. -/
noncomputable def v1112Square (D : ℝ) (m : ℕ) : ℝ :=
  4*(128*((m:ℝ)+1)^2*(Real.log (2*D*((m:ℝ)+1))/Real.log 2+1)+2)^(2*m)*
    (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17

/-- Uniform upper envelope over shorter subwords; no monotonicity of the
explicit cutoff formula needs to be assumed. -/
noncomputable def v1112UniformSquare (D : ℝ) (m : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range m, v1112Square D (k+1)

theorem v1112_square_nonneg (D : ℝ) (hD : 2 ≤ D) (m : ℕ) : 0 ≤ v1112Square D m := by
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD0 : 0 < D := by linarith
  unfold v1112Square
  positivity

theorem v1112_uniform_one (D : ℝ) (hD : 2 ≤ D) (m : ℕ) : 1 ≤ v1112UniformSquare D m := by
  unfold v1112UniformSquare
  have h : 0 ≤ ∑ k ∈ Finset.range m, v1112Square D (k+1) :=
    Finset.sum_nonneg (fun k _ => v1112_square_nonneg D hD (k+1))
  linarith

theorem v1112_square_le_uniform (D : ℝ) (hD : 2 ≤ D) (m k : ℕ) (hk : k < m) :
    v1112Square D (k+1) ≤ v1112UniformSquare D m := by
  have h := Finset.single_le_sum (f := fun j => v1112Square D (j+1))
    (fun j _ => v1112_square_nonneg D hD (j+1)) (Finset.mem_range.mpr hk)
  unfold v1112UniformSquare
  linarith

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Reindex each pure subword into the actual real dyadic compression
theorem. Inheritance and birth containment are preserved for every chosen
layer; no global label-count or extra Bessel premise is imposed. -/
theorem v1112_real_mixed_compression {Row : Type*} [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (V44Value n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ) (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d j c i, i ∈ mask d j c →
      {x | v1092WordAncestor d (v1092RealLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ d e, d ≤ e → ∀ j x, mask d j (v1092WordAncestor d (v1092RealLeaf l w (N+1) x)) ⊆
      mask e j (v1092WordAncestor e (v1092RealLeaf l w (N+1) x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (word : List (ℕ × Bool)) (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (v23RestrictL2 μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1))
        v1092WordAncestor _ _) g) = B r g) :
    (∑ r, ‖B r (v1112MixedWord (fun j => v44Projection ((v1101LocalColumns μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1)) v1092WordAncestor _ _)
      (fun j => mask (rdepth r).val j (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
      (v44PrivateColumn φ ε) hφ) j)) z word)‖^2) ≤
      4^word.length*v1112UniformSquare D word.length*‖z‖^2 := by
  classical
  let F := fun r => v1101LocalColumns μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1)) v1092WordAncestor _ _)
      (fun j => mask (rdepth r).val j (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
      (v44PrivateColumn φ ε) hφ
  let P := fun r j => v44Projection (F r j)
  let K := v1112UniformSquare D word.length*‖z‖^2
  have hU := v1112_uniform_one D hD word.length
  have hK : 0 ≤ K := mul_nonneg (by linarith) (sq_nonneg _)
  have hpure (u : List ℕ) (hu : u.length ≤ word.length) :
      (∑ r, ‖B r (v1112PureWord (P r) z u)‖^2) ≤ K := by
    cases u with
    | nil =>
      simp only [v1112PureWord]
      exact (hB z).trans (by dsimp [K]; nlinarith [mul_nonneg (show 0 ≤ v1112UniformSquare D word.length-1 by linarith) (sq_nonneg ‖z‖)])
    | cons j us =>
      let idx := v1112WordIndex (j::us)
      let mask' := fun d k c => mask d (idx k) c
      have h := v1111_real_log_compression l w hw N μ hμ z mask' birth hb φ ε hφ
        D hD hε (fun d k c i hi => hbirth d (idx k) c i hi)
        (fun d e hde k x => hinherit d e hde (idx k) x) hpath hcol
        us.length rdepth point B hB hlocal
      have h' : (∑ r, ‖B r (v1112PureWord (P r) z (j::us))‖^2) ≤
          v1112Square D (us.length+1)*‖z‖^2 := by
        simpa only [P,v1112_pure_local,List.length_cons,F,mask',idx,v1112Square,Nat.cast_add,Nat.cast_one,
          show (us.length:ℝ)+1+1 = (us.length:ℝ)+2 by ring] using h
      exact h'.trans (mul_le_mul_of_nonneg_right
        (v1112_square_le_uniform D hD word.length us.length (by simp at hu; omega)) (sq_nonneg _))
  have h := v1112_mixed_of_pure P z B word K hK hpure
  simpa only [P,F,K,mul_assoc] using h

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- Real finite Cauchy--Schwarz with no assumption about the row dimension. -/
theorem v1112_dot_square {R : Type*} [Fintype R] (a b : R → ℝ) :
    (∑ r, a r*b r)^2 ≤ (∑ r, (a r)^2)*(∑ r, (b r)^2) := by
  classical
  first | exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b | exact?

/-- Bochner averaging in the actual heterogeneous row space. Instead of
using a coordinatewise bound (which would cost the number of rows), pair
the row integrals with their vector of norms and use Cauchy--Schwarz.
The weight can be the modulus of a complex density relative to a positive
control measure. Integrability of the vector components is explicit. -/
theorem v1112_integrated_rows {S R : Type*} [MeasurableSpace S] [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℝ (Y r)]
    [∀ r, CompleteSpace (Y r)] (ν : Measure S)
    (F : (r : R) → S → Y r) (hF : ∀ r, Integrable (F r) ν)
    (weight : S → ℝ) (hw : Integrable weight ν) (hw0 : ∀ᵐ t ∂ν, 0 ≤ weight t)
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ᵐ t ∂ν, (∑ r, ‖F r t‖^2) ≤ (K*weight t)^2) :
    (∑ r, ‖∫ t, F r t ∂ν‖^2) ≤ (K*(∫ t, weight t ∂ν))^2 := by
  classical
  let a : R → ℝ := fun r => ‖∫ t, F r t ∂ν‖
  let A := Real.sqrt (∑ r, (a r)^2)
  have ha0 (r : R) : 0 ≤ a r := norm_nonneg _
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA : A^2 = ∑ r, (a r)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hi : Integrable (fun t => ∑ r, a r*‖F r t‖) ν :=
    integrable_finset_sum _ (fun r _ => (hF r).norm.const_mul (a r))
  have hp : ∀ᵐ t ∂ν, (∑ r, a r*‖F r t‖) ≤ A*K*weight t := by
    filter_upwards [hw0,hbound] with t ht hb
    have hs := v1112_dot_square a (fun r => ‖F r t‖)
    rw [← hA] at hs
    have hs' := hs.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg A))
    have hr : 0 ≤ A*K*weight t := by positivity
    by_contra! hbad
    have hh := mul_pos (sub_pos.mpr hbad) (show 0 < (∑ r, a r*‖F r t‖)+A*K*weight t by linarith)
    nlinarith [hs']
  have hint := integral_mono_ae hi (hw.const_mul (A*K)) hp
  have hint' : (∑ r, ∫ t, a r*‖F r t‖ ∂ν) ≤ (A*K)*(∫ t, weight t ∂ν) := by
    simpa only [integral_finset_sum _ (fun r _ => (hF r).norm.const_mul (a r)), integral_const_mul] using hint
  have hleft : (∑ r, (a r)^2) ≤ ∑ r, ∫ t, a r*‖F r t‖ ∂ν := by
    apply Finset.sum_le_sum
    intro r _
    rw [integral_const_mul,pow_two]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (F r)) (ha0 r)
  have hh := hleft.trans hint'
  rw [← hA] at hh
  have hwint : 0 ≤ ∫ t, weight t ∂ν := integral_nonneg_of_ae hw0
  have hKA : A ≤ K*(∫ t, weight t ∂ν) := by
    by_contra! hbad
    have ha : 0 < A := lt_of_le_of_lt (mul_nonneg hK hwint) hbad
    nlinarith [mul_pos ha (sub_pos.mpr hbad)]
  change (∑ r, (a r)^2) ≤ _
  rw [← hA]
  exact pow_le_pow_left₀ hA0 hKA 2

/-- Complex scalar weights: the integral of the modulus is the variation
cost for the density representation. The pointwise compression estimate
is applied before integration. -/
theorem v1112_weighted_rows {S R : Type*} [MeasurableSpace S] [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)] (ν : Measure S) (G : (r : R) → S → Y r)
    (a : S → ℂ) (ha : Integrable a ν)
    (hG : ∀ r, Integrable (fun t => a t • G r t) ν)
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ᵐ t ∂ν, (∑ r, ‖G r t‖^2) ≤ K^2) :
    (∑ r, ‖∫ t, a t • G r t ∂ν‖^2) ≤ (K*(∫ t, ‖a t‖ ∂ν))^2 := by
  apply v1112_integrated_rows ν (fun r t => a t • G r t) hG
    (fun t => ‖a t‖) ha.norm (Filter.Eventually.of_forall (fun t => norm_nonneg _)) K hK
  filter_upwards [hbound] with t ht
  simp only [norm_smul,mul_pow,← Finset.mul_sum]
  calc
    _ ≤ ‖a t‖^2*K^2 := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = _ := by ring

end OpenAI086

namespace OpenAI086
open scoped BigOperators

/-- A convenient explicit base for the parenthesized constant on p.10
of the paper. The exponent on the *whole* base is O(m+1). -/
noncomputable def v1112PaperBase (D : ℝ) (m : ℕ) : ℝ :=
  2048*((m:ℝ)+1)^3*Real.log (2*D)

/-- The logarithmic envelope, including all shorter words, is bounded by
an absolute base of the precise form required by Lemma 3.4. -/
theorem v1112_base_bounds (D : ℝ) (hD : 2 ≤ D) (m k : ℕ) (hk : k ≤ m) :
    4 ≤ v1112PaperBase D m ∧ (m:ℝ)+1 ≤ v1112PaperBase D m ∧
    128*((k:ℝ)+1)^2*(Real.log (2*D*((k:ℝ)+1))/Real.log 2+1)+2 ≤ v1112PaperBase D m ∧
    8*D⁻¹^2+(3+7*Real.log D/Real.log 2) ≤ v1112PaperBase D m ∧
    (64/3:ℝ)*(D⁻¹)^17 ≤ 1 := by
  let x : ℝ := (k:ℝ)+1
  let y : ℝ := (m:ℝ)+1
  let L := Real.log (2*D)
  have hD0 : 0 < D := by linarith
  have hx : 1 ≤ x := by dsimp [x]; positivity
  have hy : 1 ≤ y := by dsimp [y]; positivity
  have hxy : x ≤ y := by dsimp [x,y]; exact add_le_add_right (by exact_mod_cast hk) 1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2lo : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (1/2:ℝ) by norm_num)
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),Real.log_one] at hh
    linarith
  have hLD : Real.log D ≤ L := by
    dsimp [L]
    exact Real.log_le_log hD0 (by linarith)
  have hL : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : 0 < (4:ℝ)) (show 4 ≤ 2*D by linarith)
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h
    norm_num at h
    dsimp [L]
    linarith
  have hlogx : Real.log x ≤ x-1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog : Real.log (2*D*x) = L+Real.log x := by
    rw [Real.log_mul (by positivity : (2*D:ℝ) ≠ 0) (by linarith : x ≠ 0)]; rfl
  have hratio : Real.log (2*D*x)/Real.log 2 + 1 ≤ 4*x*L := by
    have hs : L+Real.log x ≤ 2*x*L-1 := by
      nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ L-1 by linarith)]
    have hq : Real.log (2*D*x)/Real.log 2 ≤ 4*x*L-1 := by
      apply (div_le_iff₀ h2).2
      rw [hlog]
      have hm := mul_nonneg (show 0 ≤ 4*x*L-1 by nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ L-1 by linarith)]) (show 0 ≤ Real.log 2-1/2 by linarith)
      nlinarith
    linarith
  have hx3 : x^3 ≤ y^3 := pow_le_pow_left₀ (by linarith) hxy 3
  have hy3 : y ≤ y^3 := by
    have h := mul_nonneg (show 0 ≤ y-1 by linarith) (show 0 ≤ y*(y+1) by positivity)
    nlinarith
  have hbase : v1112PaperBase D m = 2048*y^3*L := rfl
  have hyL : y^3 ≤ y^3*L := by nlinarith [mul_nonneg (pow_nonneg (show 0 ≤ y by linarith) 3) (show 0 ≤ L-1 by linarith)]
  have hsmall : 1 ≤ y^3*L := by linarith
  have hLbase : L ≤ y^3*L := by nlinarith [mul_nonneg (show 0 ≤ y^3-1 by linarith) (show 0 ≤ L by linarith)]
  have hinv : D⁻¹ ≤ (1/2:ℝ) := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hD0).2 (by linarith)
  have hinv0 : 0 ≤ D⁻¹ := by positivity
  have hrep : 8*D⁻¹^2+(3+7*Real.log D/Real.log 2) ≤ 19*L := by
    have hsq := pow_le_pow_left₀ hinv0 hinv 2
    have hr : Real.log D/Real.log 2 ≤ 2*L := by
      apply (div_le_iff₀ h2).2
      nlinarith [mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ Real.log 2-1/2 by linarith)]
    linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hbase]; linarith
  · change y ≤ _; rw [hbase]; linarith
  · change 128*x^2*(Real.log (2*D*x)/Real.log 2+1)+2 ≤ _
    rw [hbase]
    have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 128*x^2 by positivity)
    have hc := mul_le_mul_of_nonneg_right hx3 (show 0 ≤ L by linarith)
    nlinarith
  · rw [hbase]; linarith
  · have h := pow_le_pow_left₀ hinv0 hinv 17
    norm_num at h
    linarith

/-- Explicit scalar envelope for the squared mixed-word estimate. The
empty word and sum over shorter lengths are included. -/
theorem v1112_paper_square_envelope (D : ℝ) (hD : 2 ≤ D) (m : ℕ) :
    4^m*v1112UniformSquare D m ≤ (v1112PaperBase D m)^(4*(m+1)) := by
  classical
  let A := v1112PaperBase D m
  obtain ⟨hA4,hAm,_,_,_⟩ := v1112_base_bounds D hD m m le_rfl
  have hA1 : 1 ≤ A := by dsimp [A]; linarith
  have hA0 : 0 ≤ A := by linarith
  have hA5 : 5 ≤ A := by
    have hL : 1 ≤ Real.log (2*D) := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (1/2:ℝ) by norm_num)
      rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),Real.log_one] at h2
      have hh := Real.log_le_log (by norm_num : 0 < (4:ℝ)) (show 4 ≤ 2*D by linarith)
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at hh
      norm_num at hh; linarith
    have hm : 1 ≤ ((m:ℝ)+1)^3 := by
      have h : (1:ℝ) ≤ (m:ℝ)+1 := by positivity
      first | exact one_le_pow₀ h | exact one_le_pow₀ h _
    have h := mul_le_mul hm hL (by norm_num) (by positivity : 0 ≤ ((m:ℝ)+1)^3)
    dsimp [A,v1112PaperBase]
    nlinarith
  have hsingle (k : ℕ) (hk : k < m) : v1112Square D (k+1) ≤ A^(2*m+2) := by
    obtain ⟨_,_,hL,hR,herr⟩ := v1112_base_bounds D hD m (k+1) (by omega)
    let E := 128*(((k+1:ℕ):ℝ)+1)^2*(Real.log (2*D*(((k+1:ℕ):ℝ)+1))/Real.log 2+1)+2
    have hE : 0 ≤ E := by
      have hD0 : 0 < D := by linarith
      have hlog : 0 ≤ Real.log (2*D*(((k+1:ℕ):ℝ)+1)) := Real.log_nonneg (by push_cast; nlinarith)
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      dsimp [E]; positivity
    have hp : E^(2*(k+1)) ≤ A^(2*m) := by
      apply (pow_le_pow_left₀ hE hL _).trans
      exact pow_le_pow_right₀ hA1 (by omega)
    have hr0 : 0 ≤ 8*D⁻¹^2+(3+7*Real.log D/Real.log 2) := by
      have hd : 0 < D := by linarith
      have hh := Real.log_nonneg (show 1 ≤ D by linarith)
      have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
      positivity
    have hprod := mul_le_mul hp hR hr0 (pow_nonneg hA0 _)
    have hpow : 1 ≤ A^(2*m+1) := by first | exact one_le_pow₀ hA1 | exact one_le_pow₀ hA1 _
    have hbig := mul_le_mul_of_nonneg_right hA5 (pow_nonneg hA0 (2*m+1))
    change 4*E^(2*(k+1))*(8*D⁻¹^2+(3+7*Real.log D/Real.log 2))+(64/3)*(D⁻¹)^17 ≤ _
    calc
      _ ≤ 4*(A^(2*m)*A)+1 := by linarith [hprod,herr]
      _ = 4*A^(2*m+1)+1 := by rw [pow_succ A (2*m)]
      _ ≤ 5*A^(2*m+1) := by linarith
      _ ≤ A*A^(2*m+1) := hbig
      _ = A^(2*m+2) := by rw [show 2*m+2 = (2*m+1)+1 by omega, pow_succ]; ring
  have hsum : (∑ k ∈ Finset.range m, v1112Square D (k+1)) ≤ (m:ℝ)*A^(2*m+2) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range m, A^(2*m+2) := Finset.sum_le_sum (fun k hk => hsingle k (Finset.mem_range.mp hk))
      _ = _ := by simp
  have hP : 1 ≤ A^(2*m+2) := by first | exact one_le_pow₀ hA1 | exact one_le_pow₀ hA1 _
  have hU : v1112UniformSquare D m ≤ A^(2*m+3) := by
    unfold v1112UniformSquare
    have hh := mul_le_mul_of_nonneg_right hAm (pow_nonneg hA0 (2*m+2))
    rw [show 2*m+3 = (2*m+2)+1 by omega, pow_succ]
    nlinarith
  calc
    _ ≤ A^m*A^(2*m+3) := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hA4 m) hU
      (by have := v1112_uniform_one D hD m; linarith) (pow_nonneg hA0 _)
    _ = A^(m+(2*m+3)) := (pow_add _ _ _).symm
    _ ≤ A^(4*(m+1)) := pow_le_pow_right₀ hA1 (by omega)

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- Convert the explicit squared estimate into a norm estimate with the
paper's parenthesized logarithmic base. -/
theorem v1112_paper_norm_bound (D : ℝ) (hD : 2 ≤ D) (m : ℕ) (S Z : ℝ)
    (hS : 0 ≤ S) (hZ : 0 ≤ Z)
    (h : S ≤ 4^m*v1112UniformSquare D m*Z^2) :
    Real.sqrt S ≤ (v1112PaperBase D m)^(2*(m+1))*Z := by
  have hb := (v1112_base_bounds D hD m m le_rfl).1
  have hsq := h.trans (mul_le_mul_of_nonneg_right (v1112_paper_square_envelope D hD m) (sq_nonneg Z))
  let C := (v1112PaperBase D m)^(2*(m+1))
  have hC : 0 ≤ C := pow_nonneg (by linarith) _
  have he : C^2 = (v1112PaperBase D m)^(4*(m+1)) := by
    dsimp [C]
    rw [← pow_mul]
    congr 1
    omega
  have ht : S ≤ (C*Z)^2 := by rw [mul_pow,he]; exact hsq
  calc
    Real.sqrt S ≤ Real.sqrt ((C*Z)^2) := Real.sqrt_le_sqrt ht
    _ = C*Z := Real.sqrt_sq (mul_nonneg hC hZ)

/-- Positive finite measures as a special case of the weighted row integral
bound. The mass is exactly the total variation for a positive measure. -/
theorem v1112_finite_measure_rows {S R : Type*} [MeasurableSpace S] [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℝ (Y r)]
    [∀ r, CompleteSpace (Y r)] (ν : Measure S) [IsFiniteMeasure ν]
    (F : (r : R) → S → Y r) (hF : ∀ r, Integrable (F r) ν)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂ν, (∑ r, ‖F r t‖^2) ≤ K^2) :
    (∑ r, ‖∫ t, F r t ∂ν‖^2) ≤ (K*(ν Set.univ).toReal)^2 := by
  have h := v1112_integrated_rows ν F hF (fun _ => (1:ℝ)) (integrable_const 1)
    (Filter.Eventually.of_forall (fun _ => zero_le_one)) K hK (by simpa using hbound)
  simpa [integral_const, Measure.real, smul_eq_mul] using h
end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Real dyadic compression with both pure and complementary factors,
with the paper-shaped constant (C(m+1)^C log(2D))^(C(m+1)). -/
theorem v1112_real_paper_compression {Row : Type*} [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (V44Value n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ) (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d j c i, i ∈ mask d j c →
      {x | v1092WordAncestor d (v1092RealLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ d e, d ≤ e → ∀ j x, mask d j (v1092WordAncestor d (v1092RealLeaf l w (N+1) x)) ⊆
      mask e j (v1092WordAncestor e (v1092RealLeaf l w (N+1) x)))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (word : List (ℕ × Bool)) (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (v23RestrictL2 μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1))
        v1092WordAncestor _ _) g) = B r g) :
    Real.sqrt (∑ r, ‖B r (v1112MixedWord (fun j => v44Projection ((v1101LocalColumns μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1)) v1092WordAncestor _ _)
      (fun j => mask (rdepth r).val j (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
      (v44PrivateColumn φ ε) hφ) j)) z word)‖^2) ≤ (v1112PaperBase D word.length)^(2*(word.length+1))*‖z‖ := by
  apply v1112_paper_norm_bound D hD word.length _ ‖z‖ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (norm_nonneg _)
  exact v1112_real_mixed_compression l w hw N μ hμ z mask birth hb φ ε hφ D hD hε hbirth hinherit hpath hcol word rdepth point B hB hlocal

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-! V111.3: complete missing masks by inheritance along dyadic paths.
The following lemmas are source candidates, pending kernel checking. -/

/-- Truncating a binary word twice is the same as the shorter truncation. -/
theorem v1113_ancestor_comp {L : ℕ} (p : Fin L → Bool) (a b : ℕ) (h : a ≤ b) :
    v1092WordAncestor a (v1092WordAncestor b p) = v1092WordAncestor a p := by
  funext i
  by_cases hi : i.val < a
  · simp [v1092WordAncestor, hi, lt_of_lt_of_le hi h]
  · simp [v1092WordAncestor, hi]

/-- On a missing cell keep the union of masks at retained ancestors.
The union includes the cell itself if it was in the original subtree. -/
noncomputable def v1113ExtendMask {L : ℕ} {I : Type*} [DecidableEq I]
    (active : ℕ → (Fin L → Bool) → Prop)
    (M : ℕ → ℕ → (Fin L → Bool) → Finset I)
    (d j : ℕ) (p : Fin L → Bool) : Finset I := by
  classical
  exact (Finset.range (d+1)).biUnion fun a =>
    if active a (v1092WordAncestor a p) then M a j (v1092WordAncestor a p) else ∅

/-- No new labels are created: a selected label comes from an actual ancestor. -/
theorem v1113_extend_mem {L : ℕ} {I : Type*} [DecidableEq I]
    (active : ℕ → (Fin L → Bool) → Prop)
    (M : ℕ → ℕ → (Fin L → Bool) → Finset I) (d j : ℕ) (p : Fin L → Bool) (i : I) :
    i ∈ v1113ExtendMask active M d j p ↔
      ∃ a ≤ d, active a (v1092WordAncestor a p) ∧ i ∈ M a j (v1092WordAncestor a p) := by
  classical
  unfold v1113ExtendMask
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨a,ha,hi⟩
    have had : a ≤ d := by simpa using Finset.mem_range.mp ha
    by_cases h : active a (v1092WordAncestor a p)
    · exact ⟨a,had,h,by simpa [h] using hi⟩
    · simp [h] at hi
  · rintro ⟨a,ha,hact,hi⟩
    exact ⟨a,Finset.mem_range.mpr (Nat.lt_succ_of_le ha),by simpa [hact] using hi⟩

/-- Full-depth extension is inherited, even if the original family was
only defined on selected cells. -/
theorem v1113_extend_inherit {L : ℕ} {I : Type*} [DecidableEq I]
    (active : ℕ → (Fin L → Bool) → Prop)
    (M : ℕ → ℕ → (Fin L → Bool) → Finset I) (d e j : ℕ) (h : d ≤ e)
    (p : Fin L → Bool) :
    v1113ExtendMask active M d j (v1092WordAncestor d p) ⊆
      v1113ExtendMask active M e j (v1092WordAncestor e p) := by
  intro i hi
  obtain ⟨a,ha,hact,hm⟩ := (v1113_extend_mem active M d j _ i).mp hi
  rw [v1113_ancestor_comp p a d ha] at hact hm
  have hae := ha.trans h
  apply (v1113_extend_mem active M e j _ i).mpr
  exact ⟨a,hae,by rw [v1113_ancestor_comp p a e hae]; exact hact,
    by rw [v1113_ancestor_comp p a e hae]; exact hm⟩

/-- On each retained cell the extension is exactly the original mask. -/
theorem v1113_extend_agrees {L : ℕ} {I : Type*} [DecidableEq I]
    (active : ℕ → (Fin L → Bool) → Prop)
    (M : ℕ → ℕ → (Fin L → Bool) → Finset I)
    (hM : ∀ a d, a ≤ d → ∀ j p, active a (v1092WordAncestor a p) →
      active d (v1092WordAncestor d p) →
      M a j (v1092WordAncestor a p) ⊆ M d j (v1092WordAncestor d p))
    (d j : ℕ) (p : Fin L → Bool) (hd : active d (v1092WordAncestor d p)) :
    v1113ExtendMask active M d j (v1092WordAncestor d p) = M d j (v1092WordAncestor d p) := by
  ext i
  rw [v1113_extend_mem]
  constructor
  · rintro ⟨a,ha,hact,hm⟩
    rw [v1113_ancestor_comp p a d ha] at hact hm
    exact hM a d ha j p hact hd hm
  · intro hi
    exact ⟨d,le_rfl,by rw [v1113_ancestor_comp p d d le_rfl]; exact hd,
      by rw [v1113_ancestor_comp p d d le_rfl]; exact hi⟩

/-- Birth containment passes to the extended mask because ancestor
fibres contain their descendant fibres. -/
theorem v1113_extend_birth {L : ℕ} {I : Type*} [DecidableEq I] {X : Type*}
    (leaf : X → Fin L → Bool) (root : Set X) (birth : I → Set X)
    (active : ℕ → (Fin L → Bool) → Prop)
    (M : ℕ → ℕ → (Fin L → Bool) → Finset I)
    (hM : ∀ a j c i, active a c → i ∈ M a j c →
      {x | v1092WordAncestor a (leaf x) = c} ∩ root ⊆ birth i)
    (d j : ℕ) (c : Fin L → Bool) (i : I) (hi : i ∈ v1113ExtendMask active M d j c) :
    {x | v1092WordAncestor d (leaf x) = c} ∩ root ⊆ birth i := by
  obtain ⟨a,ha,hact,hm⟩ := (v1113_extend_mem active M d j c i).mp hi
  rintro x ⟨hx,hr⟩
  apply hM a j (v1092WordAncestor a c) i hact hm
  refine ⟨?_,hr⟩
  change v1092WordAncestor d (leaf x) = c at hx
  rw [← hx, v1113_ancestor_comp (leaf x) a d ha]

/-- Birth-supported columns belong to ambient L² using only a bound
on their birth set. This does not require global bounds off that set. -/
theorem v1113_birth_memLp {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set X) (F : X → H) (D : ℝ) (hD : 0 ≤ D)
    (hm : AEStronglyMeasurable (A.indicator F) μ)
    (hb : ∀ᵐ x ∂μ, x ∈ A → ‖F x‖ ≤ D) : MemLp (A.indicator F) 2 μ := by
  apply MemLp.of_bound hm D
  filter_upwards [hb] with x hx
  by_cases h : x ∈ A
  · simpa [Set.indicator_of_mem h] using hx h
  · simpa [Set.indicator_of_notMem h] using hD

/-- Restricting to an available cell cannot distinguish a birth-supported
column from any extension of that column. -/
theorem v1113_birth_restrict {X H : Type*} [Zero H] (A J : Set X)
    (F G : X → H) (hA : A ⊆ J) (h : ∀ x ∈ J, F x = G x) :
    A.indicator F = A.indicator G := by
  funext x
  by_cases hx : x ∈ A
  · simp [Set.indicator_of_mem hx, h x (hA hx)]
  · simp [Set.indicator_of_notMem hx]

/-- A polar density of modulus one has exactly the mass of its positive
control measure as variation cost. The existence of the density for a
complex measure remains a separate API/theorem obligation. -/
theorem v1113_polar_rows {S R : Type*} [MeasurableSpace S] [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)] (ν : Measure S) [IsFiniteMeasure ν]
    (G : (r : R) → S → Y r) (a : S → ℂ) (ha : Integrable a ν)
    (hunit : ∀ᵐ t ∂ν, ‖a t‖ = 1)
    (hG : ∀ r, Integrable (fun t => a t • G r t) ν)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂ν, (∑ r, ‖G r t‖^2) ≤ K^2) :
    (∑ r, ‖∫ t, a t • G r t ∂ν‖^2) ≤ (K*(ν Set.univ).toReal)^2 := by
  have h := v1112_weighted_rows ν G a ha hG K hK hbound
  have he : (∫ t, ‖a t‖ ∂ν) = (ν Set.univ).toReal := by
    calc
      _ = ∫ _t : S, (1:ℝ) ∂ν := integral_congr_ae hunit
      _ = _ := by simp [integral_const, Measure.real, smul_eq_mul]
  rwa [he] at h

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Compression on retained cells of a finite dyadic subtree via the actual inherited-mask completion. The ambient private-column MemLp premise is unchanged. -/
theorem v1113_subtree_compression {Row : Type*} [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (V44Value n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ) (hφ : ∀ i, MemLp (v44PrivateColumn φ ε i) 2 μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d j c i, active d c → i ∈ mask d j c →
      {x | v1092WordAncestor d (v1092RealLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active d (v1092WordAncestor d p) → active e (v1092WordAncestor e p) →
      mask d j (v1092WordAncestor d p) ⊆ mask e j (v1092WordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (word : List (ℕ × Bool)) (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ r, active (rdepth r).val
      (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (v23RestrictL2 μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1))
        v1092WordAncestor _ _) g) = B r g) :
    Real.sqrt (∑ r, ‖B r (v1112MixedWord (fun j => v44Projection ((v1101LocalColumns μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1)) v1092WordAncestor _ _)
      (fun j => mask (rdepth r).val j (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
      (v44PrivateColumn φ ε) hφ) j)) z word)‖^2) ≤ (v1112PaperBase D word.length)^(2*(word.length+1))*‖z‖ := by
  classical
  let extMask := v1113ExtendMask active mask
  have heq (r : Row) :
      (fun j => extMask (rdepth r).val j (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r)))) =
      (fun j => mask (rdepth r).val j (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r)))) := by
    funext j
    exact v1113_extend_agrees active mask hinherit _ _ _ (hactive r)
  have h := v1112_real_paper_compression l w hw N μ hμ z extMask birth hb φ ε hφ D hD hε
    (fun d j c i hi => v1113_extend_birth (v1092RealLeaf l w (N+1)) (Set.Ico l (l+w)) birth active mask hbirth d j c i hi)
    (fun d e hde j x => v1113_extend_inherit active mask d e j hde (v1092RealLeaf l w (N+1) x))
    hpath hcol word rdepth point B hB hlocal
  simpa only [heq] using h

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- Extend only the physical coordinate by zero off its birth set;
private coordinates keep their global labels and constant amplitudes. -/
noncomputable def v1113ExtendPhysical {X : Type*} {n : ℕ} (birth : Fin n → Set X)
    (φ : X → Fin n → ℂ) (x : X) (i : Fin n) : ℂ := by
  classical
  exact (birth i).indicator (fun y => φ y i) x

/-- The augmented zero-extension is square integrable on the ambient
finite root. Measurability of the extended column and the private
amplitude cap are explicit paper hypotheses. -/
theorem v1113_extended_private_memLp {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] (birth : Fin n → Set X)
    (φ : X → Fin n → ℂ) (ε : Fin n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hε : ∀ i, |ε i| ≤ D)
    (hm : ∀ i, AEStronglyMeasurable (v44PrivateColumn (v1113ExtendPhysical birth φ) ε i) μ)
    (hcap : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D) :
    ∀ i, MemLp (v44PrivateColumn (v1113ExtendPhysical birth φ) ε i) 2 μ := by
  intro i
  apply MemLp.of_bound (hm i) D
  filter_upwards [hcap i] with x hx
  by_cases h : x ∈ birth i
  · have he : v44PrivateColumn (v1113ExtendPhysical birth φ) ε i x = v44PrivateColumn φ ε i x := by
      simp [v44PrivateColumn,v1113ExtendPhysical,Set.indicator_of_mem h]
    rw [he]
    exact hx h
  · apply (sq_le_sq₀ (norm_nonneg _) hD).mp
    rw [v56_private_column_norm_sq]
    have hz : v1113ExtendPhysical birth φ x i = 0 := by
      simp [v1113ExtendPhysical,Set.indicator_of_notMem h]
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    rw [← sq_abs (ε i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hε i) 2

/-- The actual row map can be moved through the Bochner integral of a
strongly integrable vector family. Weighted polar integrals are covered
by choosing F to include the scalar weight. -/
theorem v1113_integrated_row_maps {S R X : Type*} [MeasurableSpace S] [Fintype R]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)] (ν : Measure S) [IsFiniteMeasure ν]
    (B : (r : R) → X →L[ℂ] Y r) (F : R → S → X)
    (hF : ∀ r, Integrable (F r) ν)
    (hBF : ∀ r, Integrable (fun t => B r (F r t)) ν)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ᵐ t ∂ν, (∑ r, ‖B r (F r t)‖^2) ≤ K^2) :
    (∑ r, ‖B r (∫ t, F r t ∂ν)‖^2) ≤ (K*(ν Set.univ).toReal)^2 := by
  have h := v1112_finite_measure_rows ν (fun r t => B r (F r t)) hBF K hK hbound
  have he (r : R) : (∫ t, B r (F r t) ∂ν) = B r (∫ t, F r t ∂ν) := by
    first | exact (B r).integral_comp_comm (hF r) | exact ((B r).integral_comp_comm (hF r)).symm
  simpa only [he] using h

end OpenAI086
