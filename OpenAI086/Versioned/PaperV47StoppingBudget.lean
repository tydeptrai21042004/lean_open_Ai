import OpenAI086.Versioned.PaperV47MeasuredMaximal
import OpenAI086.Versioned.PaperV46StoppingConstruction

/-! Integrate the actual stopping rule on the finite terminal partition.
The resulting cost counts a stopping ancestor once on each point of its
support, and hence weights it by the mass of that support. -/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- Whether the original size-stopping algorithm selects depth n. -/
def v47SizeStop (a : ℕ → ℝ) : ℕ → Prop
  | 0 => True
  | n+1 => 2*a (v46RootDepth a n) < a (n+1)

/-- The stopping-list energy is exactly the sum over selected depths;
this identity prevents double-counting a retained root at later depths. -/
theorem v47_stopping_cost_identity (a : ℕ → ℝ) (n : ℕ) :
    ((v46PathAverages a n).map (fun b => b^2)).sum =
      ∑ j ∈ Finset.range (n+1), if v47SizeStop a j then (a j)^2 else 0 := by
  classical
  induction n with
  | zero => simp [v46PathAverages,v47SizeStop]
  | succ n ih =>
    rw [Finset.sum_range_succ, v46PathAverages]
    simp only [v47SizeStop]
    split_ifs <;> simp [ih,add_comm]

/-- Measured stopping-root budget. The integral of the path list energy
is at most 16/3 of the input squared integral. The root tree must be
represented by positive-length measurable terminal cells and nested
ancestors. The integrand is cell-constant, not a discretization of f. -/
theorem v47_measured_stopping_budget {Ω Q C : Type*} [MeasurableSpace Ω]
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cell : Ω → Q)
    (hm : ∀ q, MeasurableSet {x | cell x = q})
    (ancestor : ℕ → Q → C)
    (href : ∀ i j, i ≤ j → ∀ x y, ancestor j x = ancestor j y → ancestor i x = ancestor i y)
    (f : Ω → ℝ) (hf : Integrable f μ) (hs : Integrable (fun x => (f x)^2) μ)
    (hn : ∀ x, 0 ≤ f x) (N : ℕ) :
    (∫ x, ((v46PathAverages (fun j => v37CellAverage ancestor
      (fun q => (μ {y | cell y = q}).toReal) (v47LeafMean μ cell f)
      j (ancestor j (cell x))) N).map (fun a => a^2)).sum ∂μ) ≤
      (16/3 : ℝ)*(∫ x, (f x)^2 ∂μ) := by
  let w : Q → ℝ := fun q => (μ {x | cell x = q}).toReal
  let b := v47LeafMean μ cell f
  let a : ℕ → Q → ℝ := fun j q => v37CellAverage ancestor w b j (ancestor j q)
  let M := v37RunningMax a (N+1)
  have hb (q : Q) : 0 ≤ b q := by
    apply div_nonneg (integral_nonneg hn) ENNReal.toReal_nonneg
  have ha (j : ℕ) (q : Q) : 0 ≤ a j q := by
    dsimp [a,v37CellAverage]
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro i _
      split_ifs <;> first | exact mul_nonneg ENNReal.toReal_nonneg (hb i) | exact le_rfl
    · apply Finset.sum_nonneg
      intro i _
      split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  let F : Q → ℝ := fun q => ((v46PathAverages (fun j => a j q) N).map (fun x => x^2)).sum
  have hpoint (q : Q) : F q ≤ (4/3 : ℝ)*(M q)^2 :=
    v46_actual_path_square_sum (fun j => a j q) (fun j => ha j q) N (M q)
      (fun j hj => v47_running_max_ge a (N+1) j (by omega) q)
  have hM := v47_measured_maximal_L2 μ cell hm ancestor href f hf hs (N+1)
  change (∫ x, (M (cell x))^2 ∂μ) ≤ _ at hM
  rw [v47_integral_cell_constant μ cell hm (fun q => (M q)^2)] at hM
  change (∫ x, F (cell x) ∂μ) ≤ _
  rw [v47_integral_cell_constant μ cell hm F]
  calc
    _ ≤ ∑ q, w q*((4/3 : ℝ)*(M q)^2) :=
      Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hpoint q) ENNReal.toReal_nonneg)
    _ = (4/3 : ℝ)*(∑ q, w q*(M q)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ ≤ _ := by linarith

end OpenAI086

/-! V104: identify the low/high statistics of the *constructed* stopping
list with sums over the actual selected depths. This supplies the pointwise
logarithmic estimate used in the representative-energy proof on p.11. -/
namespace OpenAI086
open scoped BigOperators

/-- No arbitrary doubling list is supplied: these statistics are computed
from the original recursive size-stopping algorithm. -/
theorem v104_stop_statistics (a : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    v46LowSum t (v46PathAverages a N) =
      (∑ j ∈ Finset.range (N+1), if v47SizeStop a j ∧ a j < t then a j else 0) ∧
    v46HighCount t (v46PathAverages a N) =
      (∑ j ∈ Finset.range (N+1), if v47SizeStop a j ∧ t ≤ a j then (1:ℕ) else 0) := by
  classical
  induction N with
  | zero => simp [v46PathAverages,v47SizeStop,v46LowSum,v46HighCount]
  | succ N ih =>
    obtain ⟨hl,hh⟩ := ih
    constructor
    · rw [Finset.sum_range_succ, v46PathAverages]
      by_cases h : 2*a (v46RootDepth a N) < a (N+1)
      · simp [h,v47SizeStop,v46LowSum,hl,add_comm]
      · simp [h,v47SizeStop,hl]
    · rw [Finset.sum_range_succ, v46PathAverages]
      by_cases h : 2*a (v46RootDepth a N) < a (N+1)
      · simp [h,v47SizeStop,v46HighCount,hh,add_comm]
      · simp [h,v47SizeStop,hh]

/-- The pointwise low-root sum and logarithmic count in the manuscript,
now in terms of the depths selected by the actual stopping rule. -/
theorem v104_actual_path_split (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (N : ℕ) (M D : ℝ) (hM : 0 < M) (hD : 2 ≤ D)
    (hmax : ∀ j ≤ N, a j ≤ M) :
    (4*D^5)*(∑ j ∈ Finset.range (N+1),
      if v47SizeStop a j ∧ a j < M/((4*D^5)*D^2) then a j else 0) ≤ 2*M/D^2 ∧
    ((∑ j ∈ Finset.range (N+1),
      if v47SizeStop a j ∧ M/((4*D^5)*D^2) ≤ a j then (1:ℕ) else 0):ℝ) ≤
        3+7*Real.log D/Real.log 2 := by
  have hh : (v46PathAverages a N).headD 0 ≤ M := by
    rw [v46_path_head]
    exact hmax _ (v46_root_depth_le a N)
  have h := v46_paper_path_split _ (v46_path_doubling a ha N) M D (4*D^5) hM hD rfl hh
  rw [(v104_stop_statistics a N _).1, (v104_stop_statistics a N _).2] at h
  exact h

/-- The bounded actual moment representatives have small total low-root
amplitude, with no factor depending on the number of depths. At a point,
representatives are zero away from selected roots and are bounded by the
size of their own stopping root times G. -/
theorem v104_low_representative_sum (a g : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (N : ℕ) (M D : ℝ) (hM : 0 < M) (hD : 2 ≤ D)
    (hmax : ∀ j ≤ N, a j ≤ M)
    (hcap : ∀ j ≤ N, g j ≤ 4*D^5*a j)
    (hzero : ∀ j ≤ N, ¬ v47SizeStop a j → g j = 0) :
    (∑ j ∈ Finset.range (N+1),
      if v47SizeStop a j ∧ M/((4*D^5)*D^2) ≤ a j then 0 else g j) ≤ 2*M/D^2 := by
  classical
  let t := M/((4*D^5)*D^2)
  calc
    _ ≤ ∑ j ∈ Finset.range (N+1), (4*D^5)*
      (if v47SizeStop a j ∧ a j < t then a j else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ N := by have := Finset.mem_range.mp hj; omega
      by_cases hs : v47SizeStop a j
      · by_cases ht : t ≤ a j
        · simp [t,hs,ht,not_lt.mpr ht]
        · have ht' : a j < t := lt_of_not_ge ht
          simpa [t,hs,ht,ht'] using hcap j hj'
      · simp [t,hs,hzero j hj' hs]
    _ = (4*D^5)*(∑ j ∈ Finset.range (N+1),
      if v47SizeStop a j ∧ a j < t then a j else 0) := by rw [Finset.mul_sum]
    _ ≤ _ := (v104_actual_path_split a ha N M D hM hD hmax).1

end OpenAI086
#print axioms OpenAI086.v104_stop_statistics
#print axioms OpenAI086.v104_actual_path_split
#print axioms OpenAI086.v104_low_representative_sum

namespace OpenAI086
open MeasureTheory
open scoped BigOperators

/-- The logarithmic representative-energy estimate with the low/high
split derived from the actual stopping algorithm. Here g_j and p_j are
respectively the norm and pairing of the moment representative at the
selected depth j, patched across disjoint roots of that depth. The
spatial patching, moment identities, integrability and maximal bound
remain explicit premises. No bound on the number of spatial depths is
used in the conclusion. -/
theorem v104_representative_energy_from_depths {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : ℕ) (a : Ω → ℕ → ℝ)
    (f M : Ω → ℝ) (g p : Fin (N+1) → Ω → ℝ) (D : ℝ)
    (hD : 2 ≤ D) (hf : ∀ x, 0 ≤ f x) (hM : ∀ x, 0 ≤ M x)
    (ha : ∀ x n, 0 ≤ a x n) (hmaxa : ∀ x j, j ≤ N → a x j ≤ M x)
    (hcap : ∀ x j, g j x ≤ 4*D^5*a x j.val)
    (hzero : ∀ x j, ¬ v47SizeStop (a x) j.val → g j x = 0)
    (hp : ∀ x j, p j x ≤ f x*g j x)
    (hfi : Integrable (fun x => (f x)^2) μ)
    (hMi : Integrable (fun x => (M x)^2) μ)
    (hgi : ∀ j, Integrable (fun x => (g j x)^2) μ)
    (hpi : ∀ j, Integrable (p j) μ)
    (hmoment : ∀ j, (∫ x, p j x ∂μ) = ∫ x, (g j x)^2 ∂μ)
    (hmax : (∫ x, (M x)^2 ∂μ) ≤ 4*(∫ x, (f x)^2 ∂μ)) :
    (∑ j, ∫ x, (g j x)^2 ∂μ) ≤
      (8*D⁻¹^2+(3+7*Real.log D/Real.log 2))*(∫ x, (f x)^2 ∂μ) := by
  classical
  let L := 3+7*Real.log D/Real.log 2
  let H : Ω → Finset (Fin (N+1)) := fun x => Finset.univ.filter (fun j =>
    0 < M x ∧ v47SizeStop (a x) j.val ∧ M x/((4*D^5)*D^2) ≤ a x j.val)
  have hDp : 0 < D := by linarith
  have hL : 0 ≤ L := by
    dsimp [L]
    have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hlow (x : Ω) : (∑ j ∈ Finset.univ \ H x, g j x) ≤ 2*D⁻¹^2*M x := by
    by_cases hm : 0 < M x
    · let t := M x/((4*D^5)*D^2)
      let G : ℕ → ℝ := fun j => if hj : j < N+1 then g ⟨j,hj⟩ x else 0
      have hG (j : ℕ) (hj : j ≤ N) : G j ≤ 4*D^5*a x j := by
        have hj' : j < N+1 := by omega
        simpa [G,hj'] using hcap x ⟨j,hj'⟩
      have hGz (j : ℕ) (hj : j ≤ N) (hs : ¬ v47SizeStop (a x) j) : G j = 0 := by
        have hj' : j < N+1 := by omega
        simpa [G,hj'] using hzero x ⟨j,hj'⟩ hs
      have hl := v104_low_representative_sum (a x) G (ha x) N (M x) D hm hD
        (hmaxa x) hG hGz
      have he : (∑ j ∈ Finset.univ \ H x, g j x) =
          ∑ j : Fin (N+1), if v47SizeStop (a x) j.val ∧ t ≤ a x j.val then 0 else G j.val := by
        rw [show Finset.univ \ H x = Finset.univ.filter (fun j => j ∉ H x) by ext j; simp,
          Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        have hj := j.isLt
        by_cases hs : v47SizeStop (a x) j.val ∧ t ≤ a x j.val <;>
          simp [H,hm,t,hs,G,hj]
      rw [he,Fin.sum_univ_eq_sum_range]
      calc
        _ ≤ 2*M x/D^2 := hl
        _ = _ := by field_simp [hDp.ne'] <;> ring
    · have hm0 : M x = 0 := le_antisymm (le_of_not_gt hm) (hM x)
      rw [hm0,mul_zero]
      apply Finset.sum_nonpos
      intro j _
      have hj : j.val ≤ N := by have := j.isLt; omega
      have haz : a x j.val = 0 := le_antisymm (by simpa [hm0] using hmaxa x j.val hj) (ha x _)
      simpa [haz] using hcap x j
  have hcard (x : Ω) : ((H x).card:ℝ) ≤ L := by
    by_cases hm : 0 < M x
    · have he : (H x).card = ∑ j : Fin (N+1),
          if v47SizeStop (a x) j.val ∧ M x/((4*D^5)*D^2) ≤ a x j.val then (1:ℕ) else 0 := by
        calc
          _ = ∑ _j ∈ H x, (1:ℕ) := by simp
          _ = _ := by simp [H,hm,Finset.sum_filter]
      rw [he,Fin.sum_univ_eq_sum_range]
      exact (v104_actual_path_split (a x) (ha x) N (M x) D hm hD (hmaxa x)).2
    · simpa [H,hm] using hL
  exact v38_integrated_representative_energy μ f M g p H D L hDp hf hM hp
    hlow hcard hfi hMi hgi hpi hmoment hmax

end OpenAI086
#print axioms OpenAI086.v104_representative_energy_from_depths
