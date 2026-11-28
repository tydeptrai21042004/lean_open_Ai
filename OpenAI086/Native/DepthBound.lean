import OpenAI086.Native.DepthGeometry
import OpenAI086.Native.LocalForm

/-! Conditional only on the missing local Lq estimate; the finite-depth
aggregation is performed on the actual V41 cells, not supplied as input. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

def LocalQBound (c0 C0 q : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ (L : V41Lattice) (I : V41Cell) (w : ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
    V41Admissible L I c0 C0 w → (∀ j, MemLp (f j) (ENNReal.ofReal q) volume) →
    ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) w f‖ ≤
      B * ∏ j, v41LocalNorm L I (ENNReal.ofReal q) (f j)

theorem cell_maximal_bound (L : V41Lattice) (I : V41Cell) (c0 C0 q : ℝ) (B : ℝ≥0∞)
    (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q) (w : ℝ → ℝ → ℂ)
    (hw : V41Admissible L I c0 C0 w) (f : Fin 4 → ℝ → ℂ)
    (hf : V41CompactInputs q f) :
    ENNReal.ofReal (L.scale I.1) * ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) w f‖ ≤
      B * ∫⁻ x in v41Interval L I, ∏ j, v41Mq q (f j) x := by
  calc
    _ = ∫⁻ _x in v41Interval L I, ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) w f‖ := by
      rw [setLIntegral_const, cell_volume, mul_comm]
    _ ≤ ∫⁻ x in v41Interval L I, B * ∏ j, v41Mq q (f j) x := by
      apply setLIntegral_mono' (by exact measurableSet_Ico)
      intro x hx
      exact (hlocal L I w f hw (fun j => (hf j).2)).trans
        (mul_le_mul_right (Finset.prod_le_prod fun j _ =>
          local_norm_le_Mq L I (by linarith) hx (f j) (hf j).2) _)
    _ = _ := lintegral_const_mul' _ _ (hB)

theorem one_depth_bound (L : V41Lattice) (S : Finset V41Cell) (s : ℤ)
    (c0 C0 q : ℝ) (B : ℝ≥0∞) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q)
    (w : V41Cell → ℝ → ℝ → ℂ) (hw : ∀ I ∈ S, V41Admissible L I c0 C0 (w I))
    (f : Fin 4 → ℝ → ℂ) (hf : V41CompactInputs q f) :
    v41LocalSum L (S.filter fun I => I.1 = s) w f ≤ B * v41MaximalIntegral q f := by
  classical
  let T := S.filter fun I => I.1 = s
  have hd : Set.PairwiseDisjoint (T : Set V41Cell) (v41Interval L) := by
    intro I hI J hJ hne
    exact cell_disjoint L I J ((Finset.mem_filter.mp hI).2.trans (Finset.mem_filter.mp hJ).2.symm) hne
  unfold v41LocalSum v41MaximalIntegral
  change (∑ I ∈ T, _) ≤ _
  calc
    _ ≤ ∑ I ∈ T, B * ∫⁻ x in v41Interval L I, ∏ j, v41Mq q (f j) x :=
      Finset.sum_le_sum fun I hI => cell_maximal_bound L I c0 C0 q B hB hlocal hq (w I)
        (hw I (Finset.mem_filter.mp hI).1) f hf
    _ = B * ∫⁻ x in ⋃ I ∈ T, v41Interval L I, ∏ j, v41Mq q (f j) x := by
      rw [lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ico), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

theorem local_sum_depth_bound (L : V41Lattice) (S : Finset V41Cell) (N : ℕ)
    (c0 C0 q : ℝ) (B : ℝ≥0∞) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q) (hdepth : V41DepthRange S N)
    (w : V41Cell → ℝ → ℝ → ℂ) (hw : ∀ I ∈ S, V41Admissible L I c0 C0 (w I))
    (f : Fin 4 → ℝ → ℂ) (hf : V41CompactInputs q f) :
    v41LocalSum L S w f ≤ (B * (N : ℝ≥0∞)) * v41MaximalIntegral q f := by
  classical
  obtain ⟨n, hn⟩ := hdepth
  let T : Finset ℤ := Finset.Ico n (n + N)
  have hcard : T.card = N := by simp [T, Int.card_Ico]
  let a := fun I : V41Cell => ENNReal.ofReal (L.scale I.1) *
    ENNReal.ofReal ‖fourLinearLocalForm (L.scale I.1) (w I) f‖
  have hpartition : (∑ s ∈ T, ∑ I ∈ S.filter (fun I => I.1 = s), a I) = ∑ I ∈ S, a I := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I hI
    have hm : I.1 ∈ T := Finset.mem_Ico.mpr (hn I hI)
    simp [hm]
  change (∑ I ∈ S, a I) ≤ _
  rw [← hpartition]
  calc
    _ ≤ ∑ s ∈ T, B * v41MaximalIntegral q f :=
      Finset.sum_le_sum fun s _ => one_depth_bound L S s c0 C0 q B hB hlocal hq w hw f hf
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ac_rfl

/-- Preliminary C_N ≤ C N, for the original infimum definition. -/
theorem CN_le_depth (c0 C0 q : ℝ) (B : ℝ≥0∞) (N : ℕ) (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q) :
    v41CN c0 C0 q N ≤ B * (N : ℝ≥0∞) := by
  unfold v41CN
  apply sInf_le
  intro L S w f hd hw hf
  exact local_sum_depth_bound L S N c0 C0 q B hB hlocal hq hd w hw f hf

theorem CN_finite (c0 C0 q : ℝ) (B : ℝ≥0∞) (N : ℕ)
    (hB : B ≠ ⊤) (hlocal : LocalQBound c0 C0 q B) (hq : 2 ≤ q) :
    v41CN c0 C0 q N < ⊤ :=
  (CN_le_depth c0 C0 q B N hB hlocal hq).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hB) (by simp))

end OpenAI086.Native
#print axioms OpenAI086.Native.CN_le_depth
#print axioms OpenAI086.Native.CN_finite
