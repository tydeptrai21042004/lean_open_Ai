import OpenAI086.Native.CellProjection
import OpenAI086.PaperProofs.PaperV98CompressionColumnEnergy
import OpenAI086.Versioned.PaperV43Lemma33
import OpenAI086.Native.LocalNormBridge
import OpenAI086.Native.OuterConcreteWindow
import OpenAI086.Versioned.PaperV41MainGoal
import OpenAI086.Versioned.PaperV41LocalTargets
import OpenAI086.Section04_QuadraticCharts.LatticeSupport
import OpenAI086.Section04_QuadraticCharts.ExactPhaseSplitting
import OpenAI086.Foundations.EntryRankSummation
import OpenAI086.PaperProofs.PaperAttemptTreePacking
import OpenAI086.PaperProofs.PaperLemma33Submodules
import OpenAI086.Section09_SparseCounting.KeyGeometry

/-! V228: manuscript-facing statement candidates (pp. 4, 15, 69–70).
Definitions of Prop are obligations, not proofs. No finite proxy is promoted
and no declaration here is claimed kernel-verified before a successful build.
-/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators ENNReal

universe u

/-- Lemma 2.1 with arbitrary normed value spaces, not scalar inputs only. -/
def v228VectorLocalNorm (L : V41Lattice) (I : V41Cell)
    {E : Type u} [NormedAddCommGroup E] (p : ℝ≥0∞) (f : ℝ → E) : ℝ≥0∞ :=
  eLpNorm f p ((ENNReal.ofReal (L.scale I.1))⁻¹ • volume.restrict (v41Interval L I))

def v228VectorAbsoluteForm (r : ℝ) (w : ℝ → ℝ → ℂ)
    {E : Fin 4 → Type u} [∀ j, NormedAddCommGroup (E j)]
    (f : (j : Fin 4) → ℝ → E j) : ℝ≥0∞ :=
  (ENNReal.ofReal r)⁻¹ ^ 2 * ∫⁻ z : ℝ × ℝ,
    ENNReal.ofReal (‖w z.1 z.2‖ * ∏ j : Fin 4, ‖f j (progressionCoordinate z.1 z.2 j)‖)

/-- The constant precedes the value spaces and the exponents. -/
def V228Lemma21VectorGoal (c0 C0 : ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (E : Fin 4 → Type u) [∀ j, NormedAddCommGroup (E j)]
      (L : V41Lattice) (I : V41Cell) (w : ℝ → ℝ → ℂ)
      (f : (j : Fin 4) → ℝ → E j) (p : Fin 4 → ℝ≥0∞),
      V41Admissible L I c0 C0 w → (∀ j, 1 ≤ p j) → (∑ j, (p j)⁻¹) ≤ 2 →
      (∀ j, AEStronglyMeasurable (f j) volume) →
      v228VectorAbsoluteForm (L.scale I.1) w f ≤
        C * ∏ j, v228VectorLocalNorm L I (p j) (f j)

/-- Lemma 3.1: both assertions for finite generations, with the local
child mass condition and no assumed generation-level contraction. -/
def V228Lemma31Goal : Prop :=
  ∀ (R : Type u) [DecidableEq R] (level : ℕ → Finset R) (parent : R → R)
    (root : R) (len cost : R → ℝ) (A ρ : ℝ),
    level 0 = {root} → (∀ r, 0 ≤ len r) → 0 ≤ A → 0 ≤ ρ → ρ < 1 →
    (∀ n r, r ∈ level (n+1) → parent r ∈ level n) →
    (∀ n r, r ∈ level n →
      (∑ s ∈ (level (n+1)).filter (fun s => parent s = r), len s) ≤ ρ * len r) →
    (∀ r, cost r ≤ A * len r) → ∀ N : ℕ,
    (∑ n ∈ Finset.range N, ∑ r ∈ level n, len r) ≤ len root / (1-ρ) ∧
    (∑ n ∈ Finset.range N, ∑ r ∈ level n, cost r) ≤ A * len root / (1-ρ)

/-- Link the existing proof to the independently named manuscript target. -/
theorem v228_lemma31_candidate : V228Lemma31Goal := by
  intro R inst level parent root len cost A ρ hroot hlen hA hρ0 hρ1 hp hc hcost N
  exact v29_attempt_tree_packing level parent root len cost A ρ hroot hlen hA hρ0 hρ1 hp hc hcost N

/-- Rational height by an equivalent numerator/positive denominator witness.
No numerical bound is imposed on real oscillation parameters. -/
def V228RatHeight (H : ℝ) (a : ℚ) : Prop :=
  ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ |(p : ℝ)| ≤ H ∧ (q : ℝ) ≤ H ∧
    a = (p : ℚ) / (q : ℚ)

/-- Ordered coordinate derivatives; for smooth functions these encode all
multi-index derivatives, including order zero. The equivalence with a
multi-index implementation is still to be checked. -/
def v228CoordinatePartial {d : ℕ} : List (Fin d) → ((Fin d → ℝ) → ℂ) →
    (Fin d → ℝ) → ℂ
  | [], f => f
  | i :: rest, f => fun x => fderiv ℝ (v228CoordinatePartial rest f) x
      (fun j => if j = i then 1 else 0)

/-- Definition 4.1 with a genuinely rational chart matrix and a smooth
compactly supported amplitude. The existing lattice sum is reused. -/
structure V228Chart where
  d : ℕ
  lam : ℝ
  β : ℝ
  θ : Fin d → ℝ
  C : Fin d → Fin d → ℚ
  χ : (Fin d → ℝ) → ℂ
  phase : ℂ
  phase_norm : ‖phase‖ = 1

def V228Chart.eval (a : V228Chart) (y : ℝ) : ℂ :=
  a.phase * v116ChartAtom a.lam a.β a.θ (fun i j => (a.C i j : ℝ)) a.χ y

def V228Chart.complexity (a : V228Chart) (c0 H : ℝ) : Prop :=
  Real.exp 2 ≤ H ∧ (a.d : ℝ) ≤ Real.log H ∧
  (∀ i j, V228RatHeight H (a.C i j)) ∧
  (∀ n : ℕ, ContDiff ℝ n a.χ) ∧
  (∀ x, a.χ x ≠ 0 → ∀ i, |x i| ≤ H) ∧
  (∀ (is : List (Fin a.d)) x,
    ‖v228CoordinatePartial is a.χ x‖ ≤
      H ^ (c0 * ((is.length : ℝ) + 1)) *
        ((is.length : ℝ) + 1) ^ (c0 * ((is.length : ℝ) + 1)))

def V228Chart.bounded (a : V228Chart) : Prop := ∀ y, ‖a.eval y‖ ≤ 1

/-- Derive the actual pointwise amplitude bound from order-zero Gevrey
control and the previously proved lattice-support estimate. -/
theorem v228_chart_bound (a : V228Chart) (c0 H : ℝ)
    (h : a.complexity c0 H) (y : ℝ) :
    ‖a.eval y‖ ≤ (2*H+1)^a.d * H^c0 := by
  obtain ⟨hH, _, _, _, hs, hd⟩ := h
  have hH0 : 0 ≤ H := (Real.exp_pos 2).le.trans hH
  have hu : ∀ x, ‖a.χ x‖ ≤ H^c0 := by
    intro x
    simpa [v228CoordinatePartial, Real.one_rpow] using hd [] x
  unfold V228Chart.eval
  rw [norm_mul, a.phase_norm, one_mul]
  exact v116_chart_atom_bound a.lam a.β a.θ _ a.χ H (H^c0)
    hH0 (Real.rpow_nonneg hH0 _) hs hu y

/-- Lemma 8.5 for arbitrary finite nested sets, with no supplied rank order.
M is an integer cardinality cap; a real cap reduces to its floor. -/
def V228Lemma85Goal : Prop :=
  ∀ (α : Type u) [DecidableEq α] (T M : ℕ) (A : ℝ)
    (S X : Fin T → Finset α),
    1 ≤ M → 0 ≤ A → Monotone S →
    (∀ t, (S t).Nonempty ∧ (S t).card ≤ M ∧ X t ⊆ S t) →
    (∀ a : α, (∑ t : Fin T, if a ∈ X t then (1 : ℝ) else 0) ≤ A) →
    (∑ t : Fin T, ((X t).card : ℝ) / ((S t).card : ℝ)) ≤ A * finiteHarmonic M

/-- Harmonic bound from the final assertion of Lemma 8.5. -/
def V228HarmonicGoal : Prop := ∀ M : ℕ, 1 ≤ M → finiteHarmonic M ≤ 1 + Real.log M

/-- The actual floor-log comparison and exceptional-density predicate. -/
def v228FloorLog {α : Type u} (S : Finset α) : ℤ :=
  Int.floor (Real.log (S.card : ℝ) / Real.log (11/10 : ℝ))

def v228BadHeight {α : Type u} [DecidableEq α] (P C Y : ℕ → ℕ → Finset α)
    (X : ℕ → Finset α) (Δ : ℕ) (β : ℝ) (i h : ℕ) : Prop :=
  h < Δ ∨ v228FloorLog (P i (h-Δ)) ≠ v228FloorLog (C i h) ∨
    (((X i ∪ Y i h) ∩ C i h).card : ℝ) / ((C i h).card : ℝ) > β

/-- Lemma 8.6, with the necessary terminal PRE ⊆ CURRENT condition
made explicit for every position (derived locally in V227).
The actual graph application must still discharge these assumptions. -/
def V228Lemma86CorrectedGoal : Prop := by
  classical
  exact ∀ (α : Type u) [DecidableEq α] (N J Δ M : ℕ) (δ β A B : ℝ)
    (P C Y : ℕ → ℕ → Finset α) (X : ℕ → Finset α),
    1 ≤ N → 0 < δ → δ < 1 → 0 < β → β < 1 → 1 ≤ Δ → Δ ≤ J → 1 ≤ M →
    0 ≤ A → 0 ≤ B →
    (∀ i < N, ∀ h ≤ J, (P i h).Nonempty ∧ (C i h).Nonempty ∧
      (P i h).card ≤ M ∧ (C i h).card ≤ M ∧ P i h ⊆ C i h) →
    (∀ i < N, ∀ h k, h ≤ k → k ≤ J → P i h ⊆ P i k ∧ C i h ⊆ C i k) →
    (∀ i, i+1 < N → ∀ h ≤ J, C i h ⊆ P (i+1) h) →
    (∀ a, (∑ i ∈ Finset.range N, if a ∈ X i then (1 : ℝ) else 0) ≤ B) →
    (∀ i < N, ∀ a, a ∉ X i →
      (∑ h ∈ Finset.range (J+1), if a ∈ Y i h then (1 : ℝ) else 0) ≤ A) →
    (∀ i < N, ∀ h ≤ J, Disjoint (Y i h) (X i)) →
    (∀ i < N, δ * ((J:ℝ)+1) <
      (((Finset.range (J+1)).filter (v228BadHeight P C Y X Δ β i)).card : ℝ)) →
    let L : ℝ := (Int.floor (Real.log M / Real.log (11/10 : ℝ)) : ℝ)
    let Q : ℝ := (Δ:ℝ)*(L+1) + β⁻¹*A*finiteHarmonic M
    2*Q/δ ≤ (J:ℝ)+1 → (N:ℝ) < 2/δ*(L+β⁻¹*B*finiteHarmonic M)

/-! V229: Section 2. Connect the actual positive-form estimates to the
manuscript-level quantifiers. In particular, the constant in Lemma 2.1
must be chosen before the vector spaces. Theorem 2.2 is stated both as
an infimum bound and directly on finite collections. No proof of the
normalized absorption assertion is assumed to be available here. -/

/-- The full vector-valued local estimate, with the same constant for
all value spaces and all admissible exponents. It includes zero norms,
infinite norms, and the infinity exponent via the scalar theorem. -/
theorem v229_lemma21_vector (c0 C0 : ℝ) (hc : 0 < c0) :
    V228Lemma21VectorGoal.{u} c0 C0 := by
  obtain ⟨C, hC, hscalar⟩ := Native.v99_lemma21_scalar c0 C0 hc
  refine ⟨C, hC, ?_⟩
  intro E inst L I w f p hw hp hs hf
  let g : Fin 4 → ℝ → ℂ := fun j x => (‖f j x‖ : ℂ)
  have hg (j : Fin 4) : AEStronglyMeasurable (g j) volume := by
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hf j).norm
  have hnorm (j : Fin 4) (x : ℝ) : ‖g j x‖ = ‖f j x‖ := by
    simp [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have heq (j : Fin 4) : v41LocalNorm L I (p j) (g j) =
      v228VectorLocalNorm L I (p j) (f j) := by
    unfold v41LocalNorm v228VectorLocalNorm
    first
    | exact eLpNorm_congr_norm (hnorm j)
    | exact eLpNorm_congr_norm_ae ((hg j).restrict.smul_measure _) ((hf j).restrict.smul_measure _) (Filter.Eventually.of_forall (hnorm j))
    | apply eLpNorm_congr_enorm; filter_upwards [] with x; rw [← ofReal_norm, ← ofReal_norm, hnorm]
  have h := hscalar L I w g p hw hp hs hg
  simp_rw [heq] at h
  unfold v41AbsoluteLocalForm at h
  simp_rw [hnorm] at h
  exact h

/-- The defining local inequality is valid for C_N plus any positive
slack. This explicitly handles an infinite maximal integral, for which
0 * ∞ = 0 in ENNReal. For finite maximal integrals no slack is needed. -/
theorem v229_CN_regularized_spec (c0 C0 q : ℝ) (hc : 0 < c0) (hq : 2 ≤ q)
    (N : ℕ) (ε : ℝ≥0∞) (hε : 0 < ε)
    (L : V41Lattice) (S : Finset V41Cell) (w : V41Cell → ℝ → ℝ → ℂ)
    (f : Fin 4 → ℝ → ℂ) (hd : V41DepthRange S N)
    (hw : ∀ I ∈ S, V41Admissible L I c0 C0 (w I))
    (hf : V41CompactInputs q f) :
    v41LocalSum L S w f ≤ (v41CN c0 C0 q N + ε) * v41MaximalIntegral q f := by
  by_cases ht : v41MaximalIntegral q f = ⊤
  · have hpos : 0 < v41CN c0 C0 q N + ε :=
      hε.trans_le (by simp)
    rw [ht, ENNReal.mul_top (ne_of_gt hpos)]
    exact le_top
  · exact (Native.CN_spec_finite_native c0 C0 q hc hq N L S w f hd hw hf ht).trans
      (_root_.mul_le_mul_left (by simp : v41CN c0 C0 q N ≤ v41CN c0 C0 q N + ε) _)

/-- The original uniform local estimate written directly on every
finite depth range, with a finite constant independent of depth. -/
def V229UniformLocalEstimate (c0 C0 : ℝ) : Prop :=
  ∃ q : ℝ, 2 < q ∧ q < 3 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (N : ℕ) (L : V41Lattice) (S : Finset V41Cell)
      (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
      V41DepthRange S N → (∀ I ∈ S, V41Admissible L I c0 C0 (w I)) →
      V41CompactInputs q f → v41LocalSum L S w f ≤ C * v41MaximalIntegral q f

/-- The infimum formulation used by the repository and the direct
manuscript estimate are equivalent. The harmless constant +1 handles
all extended-real cases without assuming every maximal integral finite. -/
theorem v229_uniform_local_iff (c0 C0 : ℝ) (hc : 0 < c0) :
    V41UniformLocalGoal c0 C0 ↔ V229UniformLocalEstimate c0 C0 := by
  constructor
  · rintro ⟨q, hq, hq3, C, hC, hN⟩
    refine ⟨q, hq, hq3, C + 1, ENNReal.add_lt_top.mpr ⟨hC, by norm_num⟩, ?_⟩
    intro N L S w f hd hw hf
    have h := v229_CN_regularized_spec c0 C0 q hc (le_of_lt hq) N 1
      (by norm_num) L S w f hd hw hf
    exact h.trans (_root_.mul_le_mul_left (add_le_add_left (hN N) 1) _)
  · rintro ⟨q, hq, hq3, C, hC, h⟩
    refine ⟨q, hq, hq3, C, hC, ?_⟩
    intro N
    apply Native.CN_le_of_bound c0 C0 q N
    intro L S w f hd hw hf
    exact h N L S w f hd hw hf

/-- First implication of Lemma 2.4 in the direct formulation of
Theorem 2.2. Proposition 2.3 remains its stated mathematical premise. -/
theorem v229_normalized_implies_uniform (c0 C0 : ℝ) (hc : 0 < c0)
    (h : V41NormalizedAbsorptionGoal c0 C0) : V229UniformLocalEstimate c0 C0 :=
  (v229_uniform_local_iff c0 C0 hc).mp (Native.outer_uniform_of_normalized c0 C0 hc h)

/-- Second implication of Lemma 2.4, at the actual admissibility constants
used by the Gevrey kernel reconstruction. The uniform local estimate is
its stated premise, not a proved assertion of Theorem 2.2. -/
theorem v229_uniform_implies_main
    (h : V229UniformLocalEstimate (1/6) Native.v106RegularConstant) : V41FullMainGoal :=
  Native.v1081_full_main_of_uniform
    ((v229_uniform_local_iff (1/6) Native.v106RegularConstant (by norm_num)).mpr h)


/-! V230: Lemmas 3.1–3.3. The active mask is local; the ambient
private-coordinate dimension is not constrained by the local budget. -/

/-- The selected local columns, in the original common value space. -/
def v230MaskedColumn {Ω : Type*} {n : ℕ} (A : Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (i : Fin n) (x : Ω) : V44Value n :=
  if i ∈ A then v44PrivateColumn φ a i x else 0

/-- A one-cell instance of the existing compression mask. -/
theorem v230_single_mask {Ω : Type*} {n : ℕ} (A : Finset (Fin n)) :
    v109CutMask (fun _ : Unit => (Set.univ : Set Ω))
      (fun _ : Unit => Set.univ) (fun _ : Unit => A) () = A := by
  classical
  ext i
  simp [v109CutMask]

theorem v230_masked_column_eq {Ω : Type*} {n : ℕ} (A : Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (i : Fin n) (x : Ω) :
    v109MaskedColumn (fun _ : Unit => (Set.univ : Set Ω))
      (fun _ : Unit => Set.univ) (fun _ : Unit => A)
      (v44PrivateColumn φ a) () i x = v230MaskedColumn A φ a i x := by
  classical
  simp [v109MaskedColumn, v230_single_mask, v230MaskedColumn]

/-- Lemma 3.2 pointwise synthesis on an arbitrary active subset, retaining
all ambient private coordinates. There is no hypothesis n ≤ D. -/
theorem v230_masked_synthesis {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (A : Finset (Fin n)) (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ)
    (D : ℝ) (hD : 0 < D) (ha : ∀ i, 1/D ≤ a i)
    (hc : (A.card : ℝ) ≤ D) (x : Ω)
    (hcol : ∀ i ∈ A, ‖v44PrivateColumn φ a i x‖ ≤ D) (c : Fin n → ℂ) :
    let b := v42L2Norm (fun i => if i ∈ A then c i else 0)
    let w := ∑ i, c i • v230MaskedColumn A φ a i x
    b / D ≤ ‖w‖ ∧ ‖w‖ ≤ D*Real.sqrt D*b := by
  classical
  have h := v109_masked_private_bounds
    (fun _ : Unit => (Set.univ : Set Ω)) (fun _ : Unit => Set.univ)
    (fun _ : Unit => A) φ a D hD ha () x (Set.mem_univ x)
    (by simpa [v230_single_mask] using hc)
    (by simpa [v230_single_mask] using hcol) c
  dsimp only at h ⊢
  simp only [v230_single_mask, v230_masked_column_eq] at h
  refine ⟨?_, h.2⟩
  apply (sq_le_sq₀ (div_nonneg (v42_l2_nonneg _) hD.le) (norm_nonneg _)).mp
  rw [div_pow]
  exact h.1

/-- Masked columns are genuinely in L² on a normalized cell; inactive
columns require neither measurability nor a column-size bound. -/
theorem v230_masked_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (D : ℝ) (hD : 0 < D)
    (hm : ∀ i ∈ A, AEStronglyMeasurable (v44PrivateColumn φ a i) μ)
    (hb : ∀ᵐ x ∂μ, ∀ i ∈ A, ‖v44PrivateColumn φ a i x‖ ≤ D) :
    ∀ i, MemLp (v230MaskedColumn A φ a i) 2 μ := by
  intro i
  by_cases hi : i ∈ A
  · have h : MemLp (v44PrivateColumn φ a i) 2 μ :=
      MemLp.of_bound (hm i hi) D (hb.mono (fun x hx => hx i hi))
    simpa [v230MaskedColumn, hi] using h
  · simp [v230MaskedColumn, hi]

/-- The D^5 local average estimate in the full ambient Bochner space.
The active-column synthesis estimates are proved above, not assumed. -/
theorem v230_masked_projection_bound {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (D : ℝ) (hD : 0 < D)
    (ha : ∀ i, 1/D ≤ a i) (hc : (A.card : ℝ) ≤ D)
    (hm : ∀ i ∈ A, AEStronglyMeasurable (v44PrivateColumn φ a i) μ)
    (hb : ∀ᵐ x ∂μ, ∀ i ∈ A, ‖v44PrivateColumn φ a i x‖ ≤ D)
    (z : Lp (V44Value n) 2 μ) :
    let Φ := v44L2Columns μ (v230MaskedColumn A φ a)
      (v230_masked_memLp μ A φ a D hD hm hb)
    ∀ᵐ x ∂μ, ‖v44Projection Φ z x‖ ≤ D^5 * (∫ y, ‖z y‖ ∂μ) := by
  classical
  dsimp only
  have h := v109_ambient_refit_bound μ Set.univ MeasurableSet.univ
    (by simp : 0 < (μ Set.univ).toReal)
    (v230MaskedColumn A φ a) (v230_masked_memLp μ A φ a D hD hm hb)
    (fun i x hx => (hx (Set.mem_univ x)).elim) z D hD
    (fun c => v42L2Norm (fun i => if i ∈ A then c i else 0))
    (fun _ => v42_l2_nonneg _) (by
      intro c
      filter_upwards [hb] with x hx _
      have hsyn := v230_masked_synthesis A φ a D hD ha hc x hx c
      dsimp only at hsyn ⊢
      refine ⟨?_, hsyn.2⟩
      rw [← div_pow]
      exact (sq_le_sq₀ (div_nonneg (v42_l2_nonneg _) hD.le) (norm_nonneg _)).mpr hsyn.1)
  filter_upwards [h] with x hx
  simpa [v109Average] using hx (Set.mem_univ x)

/-- Lemma 3.3: both conclusions simultaneously for actual nested
orthogonal projections and heterogeneous continuous linear rows. -/
theorem v230_lemma33 {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] {T : ℕ} {R : Type*} [Fintype R]
    {Y : R → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace 𝕜 (Y r)]
    (m : ℕ) (V : ℕ → Fin (T+1) → Submodule 𝕜 X)
    [∀ i n, (V i n).HasOrthogonalProjection]
    (hn : ∀ i a b, a ≤ b → V i a ≤ V i b)
    (N : R → Fin (T+1)) (B : (r : R) → X →L[𝕜] Y r)
    (hrow : ∀ x, (∑ r, ‖B r x‖^2) ≤ ‖x‖^2) (x : X) :
    V43Lemma33Goal m V N B x :=
  v43_lemma33 m V hn N B hrow x


/-- Canonical coefficient extension by zero on inactive ambient labels. -/
def v230SupportedCoeff {n : ℕ} (A : Finset (Fin n)) (c : Fin n → ℂ) : Fin n → ℂ :=
  fun i => if i ∈ A then c i else 0

theorem v230_masked_sum_eq {Ω : Type*} {n : ℕ} (A : Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (c : Fin n → ℂ) (x : Ω) :
    (∑ i, c i • v230MaskedColumn A φ a i x) =
      ∑ i, v230SupportedCoeff A c i • v44PrivateColumn φ a i x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [v230MaskedColumn, v230SupportedCoeff, hi]

/-- The actual local refit has unique zero-extended coefficients. Inactive
columns do not contribute to the span or to the uniqueness statement. -/
theorem v230_masked_refit_unique {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (hm : ∀ i, MemLp (v230MaskedColumn A φ a i) 2 μ) (z : Lp (V44Value n) 2 μ) :
    let Φ := v44L2Columns μ (v230MaskedColumn A φ a) hm
    ∃! c : Fin n → ℂ, (∀ i ∉ A, c i = 0) ∧ (∑ i, c i • Φ i) = v44Projection Φ z := by
  classical
  dsimp only
  let Φ := v44L2Columns μ (v230MaskedColumn A φ a) hm
  obtain ⟨c, hc⟩ := v44_projection_repr Φ z
  let d := v230SupportedCoeff A c
  have hd : ∀ i ∉ A, d i = 0 := by
    intro i hi
    simp [d, v230SupportedCoeff, hi]
  have hsum : (∑ i, d i • Φ i) = ∑ i, c i • Φ i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ A
    · simp [d, v230SupportedCoeff, hi]
    · have hz : Φ i = 0 := by
        apply Lp.ext
        have hz0 : (fun x => (0 : Lp (V44Value n) 2 μ) x) =ᵐ[μ] (fun _ => 0) :=
          Lp.coeFn_zero
        filter_upwards [MemLp.coeFn_toLp (hm i), hz0] with x hx hy
        change Φ i x = (0 : Lp (V44Value n) 2 μ) x
        change Φ i x = v230MaskedColumn A φ a i x at hx
        rw [hx, hy]
        simp [v230MaskedColumn, hi]
      rw [hz, smul_zero, smul_zero]
  refine ⟨d, ⟨hd, hsum.trans hc⟩, ?_⟩
  intro e he
  have hEq : (∑ i, e i • Φ i) = ∑ i, d i • Φ i := he.2.trans (hsum.trans hc).symm
  have hpoint : ∀ᵐ x ∂μ, e = d := by
    filter_upwards [v44_l2_sum_ae μ (v230MaskedColumn A φ a) hm e,
      v44_l2_sum_ae μ (v230MaskedColumn A φ a) hm d] with x hx hy
    change (∑ i, e i • Φ i) x = _ at hx
    change (∑ i, d i • Φ i) x = _ at hy
    rw [hEq] at hx
    have h := hx.symm.trans hy
    rw [v230_masked_sum_eq, v230_masked_sum_eq] at h
    have hcoeff := v44_private_pointwise_injective φ a ha x h
    funext i
    by_cases hi : i ∈ A
    · simpa [v230SupportedCoeff, hi] using congrFun hcoeff i
    · exact (he.1 i hi).trans (hd i hi).symm
  simpa only [Filter.eventually_const] using hpoint


/-- Physical residual identity on each active label, with inactive labels
retained in the ambient input space. The scalar input has zero private part. -/
theorem v230_masked_scalar_moment {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Finset (Fin n))
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (hm : ∀ i, MemLp (v230MaskedColumn A φ a i) 2 μ)
    (f : Ω → ℂ) (hf : MemLp (fun x => v45ScalarValue (n := n) (f x)) 2 μ) :
    let Φ := v44L2Columns μ (v230MaskedColumn A φ a) hm
    let z := hf.toLp (fun x => v45ScalarValue (n := n) (f x))
    ∃ c : Fin n → ℂ, (∀ i ∉ A, c i = 0) ∧
      (∑ i, c i • Φ i) = v44Projection Φ z ∧
      ∀ i ∈ A, (∫ x, (f x - (v44Projection Φ z x).ofLp 0) * star (φ x i) ∂μ) =
        (a i : ℂ)^2 * c i := by
  classical
  dsimp only
  let Φ := v44L2Columns μ (v230MaskedColumn A φ a) hm
  let z := hf.toLp (fun x => v45ScalarValue (n := n) (f x))
  let g := v44Projection Φ z
  obtain ⟨c, ⟨hcz, hc⟩, _⟩ := v230_masked_refit_unique μ A φ a ha hm z
  have hg : (fun x => g x) =ᵐ[μ] (fun x => ∑ j, c j • v230MaskedColumn A φ a j x) := by
    change (fun x => v44Projection Φ z x) =ᵐ[μ] _
    rw [← hc]
    exact v44_l2_sum_ae μ _ hm c
  have hz : (fun x => z x) =ᵐ[μ] (fun x => v45ScalarValue (n := n) (f x)) :=
    MemLp.coeFn_toLp hf
  refine ⟨c, hcz, hc, ?_⟩
  intro i hi
  let r : Ω → ℂ := fun x => inner ℂ (Φ i x) (z x) - inner ℂ (Φ i x) (g x)
  let b : ℂ := (a i : ℂ)^2 * c i
  have hi₁ : Integrable (fun x => inner ℂ (Φ i x) (z x)) μ := L2.integrable_inner _ _
  have hi₂ : Integrable (fun x => inner ℂ (Φ i x) (g x)) μ := L2.integrable_inner _ _
  have hr : Integrable r μ := hi₁.sub hi₂
  have hmom := v44_projection_moment Φ z (Φ i) (Submodule.subset_span (Set.mem_range_self i))
  have hmom' : inner ℂ (Φ i) z = inner ℂ (Φ i) g := by
    have h := congrArg (starRingEnd ℂ) hmom.symm
    simpa only [inner_conj_symm] using h
  have hzero : (∫ x, r x ∂μ) = 0 := by
    dsimp only [r]
    rw [integral_sub hi₁ hi₂, ← L2.inner_def, ← L2.inner_def, hmom', sub_self]
  have he : (fun x => (f x - (g x).ofLp 0) * star (φ x i)) =ᵐ[μ] fun x => r x + b := by
    filter_upwards [hz, hg, MemLp.coeFn_toLp (hm i)] with x hx hy hcol
    have hp : (g x).ofLp i.succ = (a i : ℂ)*c i := by
      rw [hy, v230_masked_sum_eq, v44_private_synthesis_coords]
      simp [v42Synthesis, v230SupportedCoeff, hi]
    have hcol' : Φ i x = v44PrivateColumn φ a i x := by
      change Φ i x = v230MaskedColumn A φ a i x at hcol
      simpa [v230MaskedColumn, hi] using hcol
    dsimp only [r, b]
    rw [hcol', v45_column_inner, v45_column_inner, hp, hx]
    simp only [v45ScalarValue, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ, zero_mul, add_zero]
    ring
  change (∫ x, (f x - (g x).ofLp 0) * star (φ x i) ∂μ) = b
  calc
    _ = ∫ x, (r x + b) ∂μ := integral_congr_ae he
    _ = b := by
      rw [integral_add hr (integrable_const b), hzero, zero_add]
      simp [MeasureTheory.integral_const, Measure.real]

end OpenAI086

namespace OpenAI086

/-- Candidate bridge from the ordered derivatives of Definition 4.1 to
actual Fréchet derivative jets on coordinate basis vectors. -/
theorem v23618_ordered_partials {d : ℕ} (f : (Fin d → ℝ) → ℂ)
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (k : ℕ) (ι : Fin k → Fin d) (x : Fin d → ℝ) :
    v228CoordinatePartial (List.ofFn ι) f x =
      iteratedFDeriv ℝ k f x (fun j => Pi.single (ι j) (1:ℝ)) := by
  induction k generalizing x with
  | zero => simp [v228CoordinatePartial, iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      (hf (k+1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k) x
    rw [List.ofFn_succ, v228CoordinatePartial]
    have he : v228CoordinatePartial (List.ofFn (fun j : Fin k => ι j.succ)) f =
        fun y => iteratedFDeriv ℝ k f y (fun j => Pi.single (ι j.succ) (1:ℝ)) :=
      funext (ih (fun j : Fin k => ι j.succ))
    rw [he, hD.iteratedFDeriv_succ_apply_left']
    simp [Pi.single_apply, Fin.tail]

/-- The manuscript complexity condition at an integer Gevrey order
supplies the mixed derivative hypothesis of the actual chart analysis. -/
theorem v23618_complexity_mixed (a : V228Chart) (g : ℕ) (H : ℝ)
    (h : a.complexity (g:ℝ) H) :
    V23616MixedBound a.χ (fun k => H^(g*(k+1))*((k+1:ℕ):ℝ)^(g*(k+1))) := by
  obtain ⟨_,_,_,hsm,_,hd⟩ := h
  intro k x ι
  rw [← v23618_ordered_partials a.χ hsm k ι x]
  have hb := hd (List.ofFn ι) x
  simp only [List.length_ofFn] at hb
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.rpow_natCast] using hb

end OpenAI086

#print axioms OpenAI086.v23618_ordered_partials
#print axioms OpenAI086.v23618_complexity_mixed
