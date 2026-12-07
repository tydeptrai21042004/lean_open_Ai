import OpenAI086.PaperProofs.PaperInverseParameterReduction
import OpenAI086.Section04_QuadraticCharts.InverseTransfer
import OpenAI086.Section04_QuadraticCharts.UniformInverseContract

/-! V238.24: finite-dimensional two-step coordinate quotient and polynomial
orbit infrastructure for pp.22--24. The quotient is a set quotient, not yet a
Lie manifold with a Malcev metric. The quantitative inverse statement is an
open goal, not a proof of Leng--Sah--Sawhney. -/
namespace OpenAI086
open scoped BigOperators
noncomputable section

/-- The actual coordinatewise integer lattice in a real vector space. -/
def v23824IntCoords (d : ℕ) : AddSubgroup (Fin d → ℝ) where
  carrier := {x | ∀ i, ∃ n : ℤ, x i = (n : ℝ)}
  zero_mem' := by intro i; exact ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy i
    exact ⟨a+b, by simp [Pi.add_apply, ha, hb, Int.cast_add]⟩
  neg_mem' := by
    intro x hx i
    obtain ⟨a,ha⟩ := hx i
    exact ⟨-a, by simp [Pi.neg_apply, ha, Int.cast_neg]⟩

/-- Coordinate data with genuine integrality, not a free certificate Prop. -/
structure V23824CoordinateModel where
  p : ℕ
  q : ℕ
  B : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ)
  integral : ∀ x ∈ v23824IntCoords p, ∀ y ∈ v23824IntCoords p,
    B x y ∈ v23824IntCoords q

abbrev V23824Group (M : V23824CoordinateModel) := V29TwoStep M.B

def V23824CoordinateModel.lattice (M : V23824CoordinateModel) : Subgroup (V23824Group M) :=
  V29TwoStep.v29IntegralSubgroup M.B (v23824IntCoords M.p) (v23824IntCoords M.q) M.integral

def V23824CoordinateModel.cosets (M : V23824CoordinateModel) : Setoid (V23824Group M) :=
  V29TwoStep.v29RightCosetSetoid M.B M.lattice

abbrev V23824Quotient (M : V23824CoordinateModel) := Quotient M.cosets

def v23824Class (M : V23824CoordinateModel) (a : V23824Group M) : V23824Quotient M :=
  Quotient.mk M.cosets a

theorem v23824_integer_floor (d : ℕ) (x : Fin d → ℝ) :
    (fun i => (⌊x i⌋ : ℝ)) ∈ v23824IntCoords d := by
  intro i
  exact ⟨⌊x i⌋, rfl⟩

theorem v23824_floor_range (x : ℝ) : 0 ≤ x-(⌊x⌋:ℝ) ∧ x-(⌊x⌋:ℝ) < 1 := by
  constructor
  · linarith [Int.floor_le x]
  · linarith [Int.lt_floor_add_one x]

/-- Right multiplication by a lattice element preserves the actual coset. -/
theorem v23824_class_mul (M : V23824CoordinateModel) (a l : V23824Group M)
    (hl : l ∈ M.lattice) : v23824Class M (a*l) = v23824Class M a := by
  symm
  apply Quotient.sound
  change a⁻¹*(a*l) ∈ M.lattice
  simpa [← mul_assoc] using hl

/-- Central periodicity of every function on the quotient. -/
theorem v23824_central_periodic (M : V23824CoordinateModel) (F : V23824Quotient M → ℂ)
    (z : Fin M.p → ℝ) (s t : Fin M.q → ℝ) (ht : t ∈ v23824IntCoords M.q) :
    F (v23824Class M ⟨z,s+t⟩) = F (v23824Class M ⟨z,s⟩) := by
  let a : V23824Group M := ⟨z,s⟩
  let l : V23824Group M := ⟨0,t⟩
  have hl : l ∈ M.lattice := ⟨(v23824IntCoords M.p).zero_mem,ht⟩
  have he : a*l = (⟨z,s+t⟩ : V23824Group M) := by
    apply V29TwoStep.ext <;> simp [a,l]
  rw [← he, v23824_class_mul M a l hl]

/-- A horizontal reduction followed by a central reduction gives a
representative in the unit coordinate box for every coset. This proves
coverage as a set; compactness of the quotient topology is separate. -/
theorem v23824_unit_representative (M : V23824CoordinateModel) (a : V23824Group M) :
    ∃ b : V23824Group M, v23824Class M b = v23824Class M a ∧
      (∀ i, 0 ≤ b.horizontal i ∧ b.horizontal i < 1) ∧
      (∀ i, 0 ≤ b.central i ∧ b.central i < 1) := by
  let m : Fin M.p → ℝ := fun i => (⌊a.horizontal i⌋ : ℝ)
  let u := a.central - M.B a.horizontal m
  let n : Fin M.q → ℝ := fun i => (⌊u i⌋ : ℝ)
  let l : V23824Group M := ⟨-m,-n⟩
  have hl : l ∈ M.lattice := ⟨(v23824IntCoords M.p).neg_mem (v23824_integer_floor M.p a.horizontal),
    (v23824IntCoords M.q).neg_mem (v23824_integer_floor M.q u)⟩
  refine ⟨a*l, v23824_class_mul M a l hl, ?_, ?_⟩
  · intro i
    change 0 ≤ (a.horizontal + -m) i ∧ (a.horizontal + -m) i < 1
    simpa [m, sub_eq_add_neg] using v23824_floor_range (a.horizontal i)
  · intro i
    have he : (a*l).central = u-n := by
      simp [l,u, map_neg, sub_eq_add_neg] <;> abel
    rw [he]
    simpa [n] using v23824_floor_range (u i)

/-- An actual degree-two coordinate orbit with unrestricted coefficients. -/
structure V23824OrbitData (M : V23824CoordinateModel) where
  z0 : Fin M.p → ℝ
  theta : Fin M.p → ℝ
  s0 : Fin M.q → ℝ
  s1 : Fin M.q → ℝ
  s2 : Fin M.q → ℝ

def V23824OrbitData.coords {M : V23824CoordinateModel} (a : V23824OrbitData M) (n : ℤ) :
    (Fin M.p → ℝ) × (Fin M.q → ℝ) :=
  (a.z0 + (n:ℝ) • a.theta, a.s0 + (n:ℝ) • a.s1 + (n:ℝ)^2 • a.s2)

def V23824OrbitData.eval {M : V23824CoordinateModel} (a : V23824OrbitData M) (n : ℤ) :
    V23824Group M := ⟨(a.coords n).1,(a.coords n).2⟩

/-- Right difference with an arbitrary integer increment. -/
def v23824Diff {M : V23824CoordinateModel} (h : ℤ) (g : ℤ →
    (Fin M.p → ℝ) × (Fin M.q → ℝ)) (n : ℤ) :
    (Fin M.p → ℝ) × (Fin M.q → ℝ) :=
  v25StepMul M.B (g (n+h)) (v25StepInv M.B (g n))

theorem v23824_diff_formula {M : V23824CoordinateModel} (h : ℤ)
    (g : ℤ → (Fin M.p → ℝ) × (Fin M.q → ℝ)) (n : ℤ) :
    v23824Diff (M:=M) h g n = ((g (n+h)).1-(g n).1,
      (g (n+h)).2-(g n).2-M.B ((g (n+h)).1-(g n).1) (g n).1) := by
  apply Prod.ext <;> simp [v23824Diff,v25StepMul,v25StepInv,sub_eq_add_neg,
    map_add,map_neg,LinearMap.add_apply,LinearMap.neg_apply] <;> abel

theorem v23824_orbit_horizontal {M : V23824CoordinateModel} (a : V23824OrbitData M)
    (n h : ℤ) : (a.coords (n+h)).1-(a.coords n).1 = (h:ℝ) • a.theta := by
  funext i
  simp [V23824OrbitData.coords, Int.cast_add] <;> ring

/-- Two arbitrary successive right differences are central and constant. -/
theorem v23824_orbit_second {M : V23824CoordinateModel} (a : V23824OrbitData M)
    (n h k : ℤ) : v23824Diff (M:=M) k (v23824Diff (M:=M) h a.coords) n =
      (0, (2*(h:ℝ)*(k:ℝ)) • a.s2 - ((h:ℝ)*(k:ℝ)) • M.B a.theta a.theta) := by
  rw [v23824_diff_formula, v23824_diff_formula (M:=M) h a.coords (n+k), v23824_diff_formula (M:=M) h a.coords n]
  simp only [v23824_orbit_horizontal, sub_self, map_zero, LinearMap.zero_apply, sub_zero]
  apply Prod.ext
  · rfl
  · change (a.coords (n+k+h)).2-(a.coords (n+k)).2 -
        M.B ((h:ℝ) • a.theta) (a.coords (n+k)).1 -
        ((a.coords (n+h)).2-(a.coords n).2-M.B ((h:ℝ) • a.theta) (a.coords n).1) = _
    have hB : M.B ((h:ℝ) • a.theta) (a.coords (n+k)).1 -
        M.B ((h:ℝ) • a.theta) (a.coords n).1 = ((h:ℝ)*(k:ℝ)) • M.B a.theta a.theta := by
      rw [← map_sub, v23824_orbit_horizontal]
      simp [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
    rw [show (a.coords (n+k+h)).2-(a.coords (n+k)).2 -
        M.B ((h:ℝ) • a.theta) (a.coords (n+k)).1 -
        ((a.coords (n+h)).2-(a.coords n).2-M.B ((h:ℝ) • a.theta) (a.coords n).1) =
        ((a.coords (n+k+h)).2-(a.coords (n+k)).2-((a.coords (n+h)).2-(a.coords n).2)) -
        (M.B ((h:ℝ) • a.theta) (a.coords (n+k)).1-M.B ((h:ℝ) • a.theta) (a.coords n).1) by abel, hB]
    congr 1
    funext i
    simp [V23824OrbitData.coords, Int.cast_add] <;> ring

/-- Third mixed right differences are the identity for all increments,
not only for repeated unit increments. -/
theorem v23824_orbit_third {M : V23824CoordinateModel} (a : V23824OrbitData M)
    (n h k l : ℤ) : v23824Diff (M:=M) l (v23824Diff (M:=M) k (v23824Diff (M:=M) h a.coords)) n = (0,0) := by
  rw [v23824_diff_formula, v23824_orbit_second a (n+l) h k, v23824_orbit_second a n h k]
  simp

/-- The coordinate difference is the actual right group difference. -/
theorem v23824_diff_group {M : V23824CoordinateModel} (h n : ℤ)
    (g : ℤ → (Fin M.p → ℝ) × (Fin M.q → ℝ)) :
    (⟨(v23824Diff (M:=M) h g n).1,(v23824Diff (M:=M) h g n).2⟩ : V23824Group M) =
      (⟨(g (n+h)).1,(g (n+h)).2⟩ : V23824Group M) *
        (⟨(g n).1,(g n).2⟩ : V23824Group M)⁻¹ := by
  rfl

/-- Coordinate form of the inverse-theorem output needed for p.24.
The local coordinate Lipschitz bound is NOT a definition of a Malcev metric.
This statement is an open proof obligation, stronger in representation
than the old abstract interface. Its equivalence to the cited theorem
requires a separate Malcev-coordinate theorem. -/
def V23824CoordinateInverseGoal : Prop :=
  ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧
    ∀ (L : ℕ) [NeZero (16*L)] (f : Fin L → ℂ) (δ : ℝ),
      0 < L → 0 < δ → δ ≤ 1 → (∀ j, ‖f j‖ ≤ 1) →
      δ^8 ≤ v27IntervalCubeRatio L f →
      ∃ (M : V23824CoordinateModel) (a : V23824OrbitData M)
        (F : V23824Quotient M → ℂ) (K ε : ℝ),
        0 < ε ∧ 0 ≤ K ∧
        ((M.p+M.q:ℕ):ℝ) ≤ v200InverseBudget C p δ ∧
        K ≤ Real.exp (v200InverseBudget C p δ) ∧
        ε⁻¹ ≤ Real.exp (v200InverseBudget C p δ) ∧
        (∀ x, ‖F x‖ ≤ K) ∧
        (∀ i j t, |M.B (fun a => if a=i then 1 else 0)
          (fun b => if b=j then 1 else 0) t| ≤ Real.exp (v200InverseBudget C p δ)) ∧
        (∀ x y : V23824Group M,
          (∀ i, |x.horizontal i| ≤ 2) → (∀ i, |y.horizontal i| ≤ 2) →
          ‖F (v23824Class M x)-F (v23824Class M y)‖ ≤
            K*(‖x.horizontal-y.horizontal‖+‖x.central-y.central‖)) ∧
        ε ≤ ‖(∑ j : Fin L, f j * star (F (v23824Class M (a.eval (j.val:ℤ))))) / (L:ℂ)‖

end
end OpenAI086

#print axioms OpenAI086.v23824_integer_floor
#print axioms OpenAI086.v23824_floor_range
#print axioms OpenAI086.v23824_class_mul
#print axioms OpenAI086.v23824_central_periodic
#print axioms OpenAI086.v23824_unit_representative
#print axioms OpenAI086.v23824_diff_formula
#print axioms OpenAI086.v23824_orbit_horizontal
#print axioms OpenAI086.v23824_orbit_second
#print axioms OpenAI086.v23824_orbit_third

#print axioms OpenAI086.v23824_diff_group
