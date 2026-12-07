import OpenAI086.PaperProofs.PaperInverseQuotientTopology
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! V238.26: local separation of the actual lattice and openness of the
coordinate quotient projection. These are candidates pending kernel checks.
No quantitative inverse witness is asserted. -/
namespace OpenAI086
noncomputable section

/-- An integer of absolute value strictly less than one is zero. -/
theorem v23826_integer_gap (k : ℤ) (hk : |(k : ℝ)| < 1) : k = 0 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hk
  have hl' : (-1 : ℤ) < k := by exact_mod_cast hl
  have hu' : k < (1 : ℤ) := by exact_mod_cast hu
  omega

/-- A coordinate box of radius 1/3, not a group-invariant metric ball. -/
def v23826Box (M : V23824CoordinateModel) (c : V23825Coords M) : Set (V23825Coords M) :=
  {x | (∀ i, |x.1 i-c.1 i| < (1:ℝ)/3) ∧
       (∀ i, |x.2 i-c.2 i| < (1:ℝ)/3)}

theorem v23826_box_open (M : V23824CoordinateModel) (c : V23825Coords M) :
    IsOpen (v23826Box M c) := by
  have hh : ∀ i : Fin M.p, IsOpen {x : V23825Coords M | |x.1 i-c.1 i| < (1:ℝ)/3} := by
    intro i
    exact isOpen_lt (((continuous_apply i).comp continuous_fst).sub continuous_const).abs continuous_const
  have hs : ∀ i : Fin M.q, IsOpen {x : V23825Coords M | |x.2 i-c.2 i| < (1:ℝ)/3} := by
    intro i
    exact isOpen_lt (((continuous_apply i).comp continuous_snd).sub continuous_const).abs continuous_const
  convert (isOpen_iInter_of_finite hh).inter (isOpen_iInter_of_finite hs) using 1
  ext x
  simp [v23826Box]

theorem v23826_box_center (M : V23824CoordinateModel) (c : V23825Coords M) :
    c ∈ v23826Box M c := by
  change (∀ i, |c.1 i-c.1 i| < (1:ℝ)/3) ∧ (∀ i, |c.2 i-c.2 i| < (1:ℝ)/3)
  constructor <;> intro i <;> norm_num

/-- Two points within this coordinate box cannot represent the same coset
unless they coincide. The horizontal displacement is eliminated first,
so the central bilinear correction then vanishes. -/
theorem v23826_box_injective (M : V23824CoordinateModel) (c : V23825Coords M) :
    Set.InjOn (v23825Projection M) (v23826Box M c) := by
  intro x hx y hy h
  let a : V23824Group M := ⟨x.1,x.2⟩
  let b : V23824Group M := ⟨y.1,y.2⟩
  let l := a⁻¹ * b
  have hl : l ∈ M.lattice := Quotient.exact h
  have hab : a*l = b := by simp [l, ← mul_assoc]
  change l.horizontal ∈ v23824IntCoords M.p ∧ l.central ∈ v23824IntCoords M.q at hl
  have hxx : l.horizontal = 0 := by
    funext i
    obtain ⟨k,hk⟩ := hl.1 i
    have he : y.1 i = x.1 i + (k:ℝ) := by
      have h' := congrArg (fun z : V23824Group M => z.horizontal i) hab
      simpa [a,b,Pi.add_apply,hk] using h'.symm
    have h1 := abs_lt.mp (hx.1 i)
    have h2 := abs_lt.mp (hy.1 i)
    have hgap : |(k:ℝ)| < 1 := abs_lt.mpr ⟨by linarith [h1.1,h2.1,h1.2,h2.2], by linarith [h1.1,h2.1,h1.2,h2.2]⟩
    simpa [v23826_integer_gap k hgap] using hk
  have hyy : l.central = 0 := by
    funext i
    obtain ⟨k,hk⟩ := hl.2 i
    have he : y.2 i = x.2 i + (k:ℝ) := by
      have h' := congrArg (fun z : V23824Group M => z.central i) hab
      simpa [a,b,hxx,Pi.add_apply,hk] using h'.symm
    have h1 := abs_lt.mp (hx.2 i)
    have h2 := abs_lt.mp (hy.2 i)
    have hgap : |(k:ℝ)| < 1 := abs_lt.mpr ⟨by linarith [h1.1,h2.1,h1.2,h2.2], by linarith [h1.1,h2.1,h1.2,h2.2]⟩
    simpa [v23826_integer_gap k hgap] using hk
  have hone : l = 1 := by
    apply V29TwoStep.ext
    · exact hxx
    · exact hyy
  rw [hone,mul_one] at hab
  exact Prod.ext (congrArg V29TwoStep.horizontal hab) (congrArg V29TwoStep.central hab)

/-- Each lattice point is isolated by an open ambient coordinate box.
This is an explicit discreteness criterion for the actual lattice. -/
theorem v23826_lattice_isolated (M : V23824CoordinateModel) (a : V23825Coords M)
    (ha : (⟨a.1,a.2⟩ : V23824Group M) ∈ M.lattice) :
    ∃ U : Set (V23825Coords M), IsOpen U ∧ a ∈ U ∧
      ∀ b ∈ U, (⟨b.1,b.2⟩ : V23824Group M) ∈ M.lattice → b = a := by
  refine ⟨v23826Box M a,v23826_box_open M a,v23826_box_center M a,?_⟩
  intro b hb hbl
  apply v23826_box_injective M a hb (v23826_box_center M a)
  apply Quotient.sound
  change (⟨b.1,b.2⟩ : V23824Group M)⁻¹ * ⟨a.1,a.2⟩ ∈ M.lattice
  exact M.lattice.mul_mem (M.lattice.inv_mem hbl) ha

/-- Right translation expressed in the actual Euclidean coordinates. -/
def v23826Right (M : V23824CoordinateModel) (l : V23824Group M)
    (x : V23825Coords M) : V23825Coords M :=
  (x.1+l.horizontal,x.2+l.central+M.B x.1 l.horizontal)

theorem v23826_right_continuous (M : V23824CoordinateModel) (l : V23824Group M) :
    Continuous (v23826Right M l) := by
  let A : (Fin M.p → ℝ) →ₗ[ℝ] (Fin M.q → ℝ) :=
    { toFun := fun z => M.B z l.horizontal
      map_add' := by intros; simp [LinearMap.add_apply]
      map_smul' := by intros; simp [LinearMap.smul_apply] }
  have hA : Continuous A := A.continuous_of_finiteDimensional
  exact (continuous_fst.add continuous_const).prodMk
    ((continuous_snd.add continuous_const).add (hA.comp continuous_fst))

/-- Saturating an open set by right lattice translates gives an open set.
Hence the coordinate quotient projection is open. -/
theorem v23826_projection_open (M : V23824CoordinateModel) :
    letI : TopologicalSpace (V23824Quotient M) := v23825QuotientTopology M
    IsOpenMap (v23825Projection M) := by
  letI : TopologicalSpace (V23824Quotient M) := v23825QuotientTopology M
  intro U hU
  change @IsOpen _ (TopologicalSpace.coinduced (v23825Projection M) inferInstance) (v23825Projection M '' U)
  apply isOpen_coinduced.mpr
  have he : v23825Projection M ⁻¹' (v23825Projection M '' U) =
      ⋃ l : M.lattice, (v23826Right M l.val) ⁻¹' U := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,h⟩ := hx
      let a : V23824Group M := ⟨x.1,x.2⟩
      let b : V23824Group M := ⟨y.1,y.2⟩
      let l := a⁻¹*b
      have hl : l ∈ M.lattice := Quotient.exact h.symm
      have hab : a*l = b := by simp [l, ← mul_assoc]
      apply Set.mem_iUnion.mpr
      refine ⟨⟨l,hl⟩,?_⟩
      have hr : v23826Right M l x = y := Prod.ext
        (congrArg V29TwoStep.horizontal hab) (congrArg V29TwoStep.central hab)
      change v23826Right M l x ∈ U
      rwa [hr]
    · intro hx
      obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hx
      refine ⟨v23826Right M l.val x,hl,?_⟩
      exact v23824_class_mul M ⟨x.1,x.2⟩ l.val l.property
  rw [he]
  exact isOpen_iUnion (fun l => hU.preimage (v23826_right_continuous M l.val))

end
end OpenAI086

#print axioms OpenAI086.v23826_integer_gap
#print axioms OpenAI086.v23826_box_open
#print axioms OpenAI086.v23826_box_center
#print axioms OpenAI086.v23826_box_injective
#print axioms OpenAI086.v23826_lattice_isolated
#print axioms OpenAI086.v23826_right_continuous
#print axioms OpenAI086.v23826_projection_open
