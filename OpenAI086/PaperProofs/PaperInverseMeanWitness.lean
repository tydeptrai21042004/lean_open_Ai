import OpenAI086.PaperProofs.PaperInverseConcreteCoordinates

/-! V238.28: an unconditional restricted inverse witness for functions
with a large mean. This uses an actual coordinate quotient, rather than
an arbitrary certificate proposition. The general inverse implication
from a large U³ norm is not proved here. -/
namespace OpenAI086
open scoped BigOperators
noncomputable section

/-- A zero-dimensional (trivial) coordinate nilpotent group. -/
def v23828TrivialModel : V23824CoordinateModel where
  p := 0
  q := 0
  B := 0
  integral := by
    intro x hx y hy i
    exact Fin.elim0 i

/-- Constant orbit in the trivial quotient. -/
def v23828TrivialOrbit : V23824OrbitData v23828TrivialModel where
  z0 := 0
  theta := 0
  s0 := 0
  s1 := 0
  s2 := 0

/-- For a large mean the quantitative coordinate-witness conditions of
V23824CoordinateInverseGoal have explicit witnesses. Fixed constants
C=1 and p=1 suffice if the mean is at least the indicated exponential
threshold. This is only the large-mean branch, not general LSS. -/
theorem v23828_large_mean_witness (L : ℕ) (f : Fin L → ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmean : Real.exp (-(v200InverseBudget 1 1 δ)) ≤ ‖(∑ j : Fin L, f j)/(L:ℂ)‖) :
    ∃ (M : V23824CoordinateModel) (a : V23824OrbitData M)
      (F : V23824Quotient M → ℂ) (K ε : ℝ),
      0 < ε ∧ 0 ≤ K ∧
      ((M.p+M.q:ℕ):ℝ) ≤ v200InverseBudget 1 1 δ ∧
      K ≤ Real.exp (v200InverseBudget 1 1 δ) ∧
      ε⁻¹ ≤ Real.exp (v200InverseBudget 1 1 δ) ∧
      (∀ x, ‖F x‖ ≤ K) ∧
      (∀ i j t, |M.B (fun a => if a=i then 1 else 0)
        (fun b => if b=j then 1 else 0) t| ≤ Real.exp (v200InverseBudget 1 1 δ)) ∧
      (∀ x y : V23824Group M,
        (∀ i, |x.horizontal i| ≤ 2) → (∀ i, |y.horizontal i| ≤ 2) →
        ‖F (v23824Class M x)-F (v23824Class M y)‖ ≤
          K*(‖x.horizontal-y.horizontal‖+‖x.central-y.central‖)) ∧
      ε ≤ ‖(∑ j : Fin L, f j * star (F (v23824Class M (a.eval (j.val:ℤ))))) / (L:ℂ)‖ := by
  let t := v200InverseBudget 1 1 δ
  have ht : 0 ≤ t := by
    have hlog : 0 ≤ Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hδ).2 (by linarith))
    dsimp [t,v200InverseBudget]
    positivity
  refine ⟨v23828TrivialModel,v23828TrivialOrbit,fun _ => 1,1,Real.exp (-t),
    Real.exp_pos _,by norm_num,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [v23828TrivialModel] using ht
  · exact Real.one_le_exp_iff.mpr ht
  · simp [Real.exp_neg]
  · intro x; simp
  · intro i; exact Fin.elim0 i
  · intro x y hx hy
    simp only [sub_self,norm_zero,one_mul]
    positivity
  · simpa using hmean

end
end OpenAI086

#print axioms OpenAI086.v23828_large_mean_witness
