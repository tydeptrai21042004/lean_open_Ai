import OpenAI086.PaperProofs.PaperInverseConcreteCoordinates
import Mathlib.Topology.Order.Compact

/-! V238.25: the actual coordinate quotient has a compact quotient topology.
The half-open coordinate box gives unique representatives, not a continuous
section. This does not yet establish the Lie manifold atlas or the quantitative
inverse theorem. -/
namespace OpenAI086
noncomputable section

/-- Two points in the half-open unit interval cannot differ by a nonzero integer. -/
theorem v23825_unit_integer_unique (x y : ℝ) (k : ℤ)
    (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (h : y = x + (k : ℝ)) : x = y := by
  have hlo : (-1 : ℝ) < (k : ℝ) := by linarith [hx.1,hx.2,hy.1,hy.2]
  have hhi : (k : ℝ) < 1 := by linarith [hx.1,hx.2,hy.1,hy.2]
  have hli : (-1 : ℤ) < k := by exact_mod_cast hlo
  have hii : k < (1 : ℤ) := by exact_mod_cast hhi
  have hk : k = 0 := by omega
  simpa [hk] using h.symm

/-- The half-open coordinate box. -/
def V23825InUnitBox (M : V23824CoordinateModel) (a : V23824Group M) : Prop :=
  (∀ i, 0 ≤ a.horizontal i ∧ a.horizontal i < 1) ∧
  (∀ i, 0 ≤ a.central i ∧ a.central i < 1)

/-- Equal right cosets have at most one half-open-box representative. -/
theorem v23825_unit_unique (M : V23824CoordinateModel) (a b : V23824Group M)
    (ha : V23825InUnitBox M a) (hb : V23825InUnitBox M b)
    (h : v23824Class M a = v23824Class M b) : a = b := by
  have hr : M.cosets.r a b := Quotient.exact h
  let l := a⁻¹ * b
  have hl : l ∈ M.lattice := hr
  have hab : a*l = b := by simp [l, ← mul_assoc]
  change l.horizontal ∈ v23824IntCoords M.p ∧ l.central ∈ v23824IntCoords M.q at hl
  have hh : a.horizontal = b.horizontal := by
    funext i
    obtain ⟨k,hk⟩ := hl.1 i
    have he : b.horizontal i = a.horizontal i + (k:ℝ) := by
      rw [← hab]
      simp [Pi.add_apply,hk]
    exact v23825_unit_integer_unique _ _ k (ha.1 i) (hb.1 i) he
  have hz : l.horizontal = 0 := by
    have he : a.horizontal + l.horizontal = b.horizontal := by
      simpa only [V29TwoStep.v29_mul_horizontal] using congrArg (fun x : V23824Group M => x.horizontal) hab
    rw [← hh] at he
    exact add_left_cancel (show a.horizontal + l.horizontal = a.horizontal + 0 by simpa using he)
  have hs : a.central = b.central := by
    funext i
    obtain ⟨k,hk⟩ := hl.2 i
    have he : b.central i = a.central i + (k:ℝ) := by
      rw [← hab]
      simp [hz,Pi.add_apply,hk]
    exact v23825_unit_integer_unique _ _ k (ha.2 i) (hb.2 i) he
  apply V29TwoStep.ext
  · exact hh
  · exact hs

/-- Every quotient point has exactly one half-open-box representative. -/
theorem v23825_exists_unique_rep (M : V23824CoordinateModel) (q : V23824Quotient M) :
    ∃! a : V23824Group M, v23824Class M a = q ∧ V23825InUnitBox M a := by
  induction q using Quotient.inductionOn with
  | _ a =>
    obtain ⟨b,hb,hx,hy⟩ := v23824_unit_representative M a
    refine ⟨b,⟨hb,hx,hy⟩,?_⟩
    intro c hc
    exact v23825_unit_unique M c b hc.2 ⟨hx,hy⟩ (hc.1.trans hb.symm)

abbrev V23825Coords (M : V23824CoordinateModel) :=
  (Fin M.p → ℝ) × (Fin M.q → ℝ)

/-- The canonical quotient map from Euclidean coordinates. -/
def v23825Projection (M : V23824CoordinateModel) (x : V23825Coords M) : V23824Quotient M :=
  v23824Class M ⟨x.1,x.2⟩

/-- The quotient topology, coinduced by the actual coordinate projection. -/
def v23825QuotientTopology (M : V23824CoordinateModel) : TopologicalSpace (V23824Quotient M) :=
  TopologicalSpace.coinduced (v23825Projection M) inferInstance

/-- The closed unit box, whose image covers the quotient. -/
def v23825ClosedBox (M : V23824CoordinateModel) : Set (V23825Coords M) :=
  (Set.Icc (0 : Fin M.p → ℝ) 1) ×ˢ (Set.Icc (0 : Fin M.q → ℝ) 1)

theorem v23825_box_compact (M : V23824CoordinateModel) : IsCompact (v23825ClosedBox M) := by
  exact (isCompact_Icc : IsCompact (Set.Icc (0 : Fin M.p → ℝ) 1)).prod
    (isCompact_Icc : IsCompact (Set.Icc (0 : Fin M.q → ℝ) 1))

theorem v23825_projection_continuous (M : V23824CoordinateModel) :
    @Continuous (V23825Coords M) (V23824Quotient M) inferInstance
      (v23825QuotientTopology M) (v23825Projection M) := by
  exact continuous_coinduced_rng

theorem v23825_box_image (M : V23824CoordinateModel) :
    v23825Projection M '' v23825ClosedBox M = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨a,ha,_⟩ := v23825_exists_unique_rep M q
  refine ⟨(a.horizontal,a.central),?_,ha.1⟩
  change (0 ≤ a.horizontal ∧ a.horizontal ≤ 1) ∧ (0 ≤ a.central ∧ a.central ≤ 1)
  exact ⟨⟨fun i => (ha.2.1 i).1,fun i => (ha.2.1 i).2.le⟩,
    ⟨fun i => (ha.2.2 i).1,fun i => (ha.2.2 i).2.le⟩⟩

/-- Compactness in the quotient topology, not the topology of the
half-open box. No continuity of the choice of representative is assumed. -/
theorem v23825_quotient_compact (M : V23824CoordinateModel) :
    @CompactSpace (V23824Quotient M) (v23825QuotientTopology M) := by
  letI : TopologicalSpace (V23824Quotient M) := v23825QuotientTopology M
  constructor
  rw [← v23825_box_image M]
  exact (v23825_box_compact M).image (v23825_projection_continuous M)

end
end OpenAI086

#print axioms OpenAI086.v23825_unit_integer_unique
#print axioms OpenAI086.v23825_unit_unique
#print axioms OpenAI086.v23825_exists_unique_rep
#print axioms OpenAI086.v23825_box_compact
#print axioms OpenAI086.v23825_projection_continuous
#print axioms OpenAI086.v23825_box_image
#print axioms OpenAI086.v23825_quotient_compact
