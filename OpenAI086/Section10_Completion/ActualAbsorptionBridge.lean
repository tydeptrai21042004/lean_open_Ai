import OpenAI086.Versioned.PaperV57BaseSummation
import OpenAI086.Native.OuterConcreteWindow

/-! Section 10.4: integrate the exact local sum with the cutoff and
accuracy-series argument. The input below is the remaining analytic
base-expansion construction, not the normalized absorption conclusion.
The starting log is chosen before N, the tree, and the input functions.
No unconditional Theorem 1.1 is claimed. -/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators ENNReal

/-- Real representation of the original (nonnegative) length-weighted sum. -/
def v219RealLocalSum (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ) : ℝ :=
  ∑ I ∈ S, L.scale I.1 * ‖fourLinearLocalForm (L.scale I.1) (w I) f‖

theorem v219_real_local_sum_eq (L : V41Lattice) (S : Finset V41Cell)
    (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ) :
    ENNReal.ofReal (v219RealLocalSum L S w f) = v41LocalSum L S w f := by
  unfold v219RealLocalSum v41LocalSum
  rw [ENNReal.ofReal_sum_of_nonneg (fun I _ => mul_nonneg (L.scale_pos I.1).le (norm_nonneg _))]
  apply Finset.sum_congr rfl
  intro I _
  rw [ENNReal.ofReal_mul (L.scale_pos I.1).le]

/-- Data of the true base expansion on a single normalized tree, after
summing the bounded number of patterns and segment/restart families.
The estimate for each tuple and the vanishing terminal residual must be
constructed by the earlier analytic sections. -/
structure V219CutoffData (A c θ k B initial CN R L : ℝ) where
  tuples : ℕ → Finset ℕ
  cost : ℕ → ℕ → ℝ
  remainder : ℕ → ℝ
  count : ∀ j, ((tuples j).card : ℝ) ≤ B*((j:ℝ)+12)
  tuple_bound : ∀ j i, i ∈ tuples j →
    cost j i ≤ Real.exp (-c*(v42Accuracy A k j)^θ)*(1+CN)*R
  cutoff_bound : ∀ n, L ≤ initial*R + (∑ j ∈ Finset.range n, ∑ i ∈ tuples j, cost j i) + remainder n
  residual_limit : Filter.Tendsto remainder Filter.atTop (nhds 0)

/-- Limit passage on a fixed finite tree. This version takes no limit of
C_N and needs neither uniform convergence across trees nor a uniform
bound on the total number of terms. -/
theorem v219_cutoff_residual_absorb (A c θ k B initial CN R L ε : ℝ)
    (hB : 0 ≤ B) (hCN : 0 ≤ CN) (hR : 0 ≤ R)
    (data : V219CutoffData A c θ k B initial CN R L)
    (hs : Summable (fun j : ℕ => ((j:ℝ)+12)*Real.exp (-c*(v42Accuracy A k j)^θ)))
    (ht : (∑' j : ℕ, ((j:ℝ)+12)*Real.exp (-c*(v42Accuracy A k j)^θ)) ≤ ε) :
    L ≤ (initial+B*ε+B*ε*CN)*R := by
  have hcut (n : ℕ) := v57_tuple_cutoff_bound data.tuples data.cost
    (fun j => Real.exp (-c*(v42Accuracy A k j)^θ)) B CN R ε 12 n hB hCN hR
    (fun _ => (Real.exp_pos _).le) data.count data.tuple_bound hs ht
  have hb (n : ℕ) : L-data.remainder n ≤ (initial+B*ε+B*ε*CN)*R := by
    have h := data.cutoff_bound n
    linarith [hcut n]
  have hl : Filter.Tendsto (fun n => L-data.remainder n) Filter.atTop (nhds L) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub data.residual_limit)
  exact le_of_tendsto hl (Filter.Eventually.of_forall hb)

/-- Precise remaining Section 5–10 construction on the actual normalized
rooted trees. Constants A,c,θ,B,K are fixed before the initial log and
all data, while the finite leading-level cost is allowed to depend on k.
This is an explicit mathematical obligation; it is not a proved theorem. -/
def V219ExpansionInput (c0 C0 q A c θ B K : ℝ) : Prop :=
  ∀ k : ℝ, K ≤ k → 1 ≤ k → ∃ initial : ℝ, 0 ≤ initial ∧
    ∀ (N : ℕ) (L : V41Lattice) (T S : Finset V41Cell) (R : V41Cell)
      (w : V41Cell → ℝ → ℝ → ℂ) (f : Fin 4 → ℝ → ℂ),
      V41RootedTree L T R → S ⊆ T → V41DepthRange S N →
      (∀ I ∈ S, V41Admissible L I c0 C0 (w I)) →
      (∀ j, AEStronglyMeasurable (f j) volume) →
      (∀ I ∈ T, ∀ j, v41LocalNorm L I (ENNReal.ofReal q) (f j) ≤ 1) →
      Nonempty (V219CutoffData A c θ k B initial (v41CN c0 C0 q N).toReal
        (L.scale R.1) (v219RealLocalSum L S w f))

/-- Proposition 2.3 follows from the actual expansion construction. The
accuracy start and the leading constant are chosen uniformly in N.
The finite-C_N property is taken from the original Section 2 proof. -/
theorem v219_normalized_of_expansion (c0 C0 q A c θ B K : ℝ)
    (hc0 : 0 < c0) (hq : 2 < q) (hq3 : q < 3) (hA : 2 ≤ A)
    (hc : 0 < c) (hθ : 0 < θ) (hB : 0 < B)
    (hexp : V219ExpansionInput c0 C0 q A c θ B K) :
    V41NormalizedAbsorptionGoal c0 C0 := by
  refine ⟨q,hq,hq3,1,by norm_num,?_⟩
  intro b hb _
  obtain ⟨k,hK,hk,hs,ht⟩ := v42_choose_accuracy_start A c θ (b/B) K 12 hA hc hθ
    (div_pos hb hB) (by decide)
  obtain ⟨initial,hi,hdata⟩ := hexp k hK hk
  refine ⟨ENNReal.ofReal (initial+b), ENNReal.ofReal_lt_top, ?_⟩
  intro N L T S R w f htree hsub hd hw hf hn
  obtain ⟨data⟩ := hdata N L T S R w f htree hsub hd hw hf hn
  let CN := v41CN c0 C0 q N
  have hfinite : CN ≠ ⊤ := (Native.CN_finite_native c0 C0 q hc0 hq.le N).ne
  have hreal := v219_cutoff_residual_absorb A c θ k B initial CN.toReal
    (L.scale R.1) (v219RealLocalSum L S w f) (b/B) hB.le ENNReal.toReal_nonneg
    (L.scale_pos R.1).le data hs ht
  rw [show B*(b/B)=b by field_simp [hB.ne']] at hreal
  have hh := ENNReal.ofReal_le_ofReal hreal
  rw [v219_real_local_sum_eq, ENNReal.ofReal_mul (by positivity : 0 ≤ initial+b+b*CN.toReal),
    ENNReal.ofReal_add (add_nonneg hi hb.le) (mul_nonneg hb.le ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hb.le, ENNReal.ofReal_toReal hfinite] at hh
  exact hh

/-- Final conditional composition with both actual implications of Lemma
2.4, including the concrete continuous principal-value reconstruction.
The sole remaining premise here is the explicitly stated construction
above, which this module does not establish. -/
theorem v220_full_main_of_base_expansion (q A c θ B K : ℝ)
    (hq : 2 < q) (hq3 : q < 3) (hA : 2 ≤ A) (hc : 0 < c)
    (hθ : 0 < θ) (hB : 0 < B)
    (hexp : V219ExpansionInput (1/6) Native.v106RegularConstant q A c θ B K) :
    V41FullMainGoal :=
  Native.v1081_full_main_of_normalized
    (v219_normalized_of_expansion _ _ q A c θ B K (by norm_num) hq hq3 hA hc hθ hB hexp)

end OpenAI086
