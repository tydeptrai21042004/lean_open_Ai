import OpenAI086.Versioned.PaperV50StageProjectionBridge
import OpenAI086.Versioned.PaperV46CompressionAssembly
import OpenAI086.Versioned.PaperV49ErrorRows
import OpenAI086.PaperProofs.PaperConcreteRestrictions
import OpenAI086.Versioned.PaperV44PrivateRefit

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
