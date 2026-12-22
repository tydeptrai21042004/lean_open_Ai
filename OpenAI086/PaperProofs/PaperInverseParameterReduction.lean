import OpenAI086.PaperTargets.ExactStatements
import OpenAI086.PaperProofs.PaperInverseFloorTransfer

/-! V238.23: sampled chart parameter reduction (manuscript p.25).
The entire lattice sum is reindexed, not a truncated proxy. The common
positive denominator and integer matrix are explicit inputs. The lifted
Gevrey chart construction and LSS input remain separate obligations.
Proof candidates: kernel compilation pending. -/
namespace OpenAI086
open scoped BigOperators
noncomputable section

/-- The remainder after reducing a real frequency modulo a positive period. -/
def v23823Rem (P x : ℝ) : ℝ := x-P*(⌊x/P⌋:ℝ)

theorem v23823_rem_nonneg (P x : ℝ) (hP : 0 < P) :
    0 ≤ v23823Rem P x := by
  unfold v23823Rem
  have h := (le_div_iff₀ hP).mp (Int.floor_le (x/P))
  nlinarith

theorem v23823_rem_lt (P x : ℝ) (hP : 0 < P) :
    v23823Rem P x < P := by
  unfold v23823Rem
  have h := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x/P))
  nlinarith

/-- Whole chart term, including the ordinary quadratic phase. -/
def v23823Term {d : ℕ} (C : Fin d → Fin d → ℝ)
    (χ : (Fin d → ℝ) → ℂ) (lam β y : ℝ)
    (x : Fin d → ℝ) (n : Fin d → ℤ) : ℂ :=
  χ (fun i => x i-(n i:ℝ)) *
    v115Phase (lam*y^2+β*y+v23616Bilinear C x (fun i => x i-(n i:ℝ)))

theorem v23823_chart_sum {d : ℕ} (C : Fin d → Fin d → ℝ)
    (χ : (Fin d → ℝ) → ℂ) (lam β : ℝ) (θ : Fin d → ℝ) (y : ℝ) :
    v116ChartAtom lam β θ C χ y =
      ∑' n : Fin d → ℤ, v23823Term C χ lam β y (fun i => θ i*y) n := by
  unfold v116ChartAtom
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold v116HorizontalTerm v23823Term v23616Bilinear
  rw [v115_phase_add]
  ring

/-- Scaling both slots of the bilinear expression scales it quadratically. -/
theorem v23823_bilin_scale {d : ℕ} (C : Fin d → Fin d → ℝ)
    (x w : Fin d → ℝ) (y : ℝ) :
    v23616Bilinear C (fun i => x i*y) (fun i => w i*y) =
      v23616Bilinear C x w*y^2 := by
  unfold v23616Bilinear
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Translate an arbitrary lattice index by the denominator-cleared
vector q*k, then remove the resulting integral phase. -/
theorem v23823_shift_term {d : ℕ} (P : ℕ)
    (C : Fin d → Fin d → ℝ) (K : Fin d → Fin d → ℤ)
    (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*C i j)
    (χ : (Fin d → ℝ) → ℂ) (lam β : ℝ) (θ q0 : Fin d → ℝ)
    (q : Fin d → ℤ) (k : ℤ) (n : Fin d → ℤ)
    (hq : ∀ i, q0 i = (P:ℝ)*(q i:ℝ)) :
    v23823Term C χ lam β (k:ℝ) (fun i => (θ i+q0 i)*(k:ℝ))
      (fun i => n i+(P:ℤ)*q i*k) =
    v23823Term C χ (lam+v23616Bilinear C q0 θ) β (k:ℝ)
      (fun i => θ i*(k:ℝ)) n := by
  let x : Fin d → ℝ := fun i => θ i*(k:ℝ)
  let t : Fin d → ℝ := fun i => q0 i*(k:ℝ)
  let nr : Fin d → ℝ := fun i => (n i:ℝ)
  have hx : (fun i => (θ i+q0 i)*(k:ℝ)) = x+t := by
    funext i; simp [x,t,add_mul]
  have hw : (fun i => (θ i+q0 i)*(k:ℝ)-((n i+(P:ℤ)*q i*k:ℤ):ℝ)) = x-nr := by
    funext i
    simp only [x,nr,Pi.sub_apply,Int.cast_add,Int.cast_mul,Int.cast_natCast,hq]
    ring
  have hi : v23616Bilinear C t nr =
      ((∑ i, ∑ j, (q i*k)*K i j*n j : ℤ):ℝ) := by
    have ht : t = fun i => (P:ℝ)*((q i*k:ℤ):ℝ) := by
      funext i; simp [t,hq,mul_assoc]
    rw [ht]
    exact v115_lattice_pair_integral P C K (fun i => q i*k) n hK
  have hs : v23616Bilinear C t x = v23616Bilinear C q0 θ*(k:ℝ)^2 :=
    v23823_bilin_scale C q0 θ (k:ℝ)
  unfold v23823Term
  rw [hw,hx,v23619_bilin_add_left,v23619_bilin_sub_right C t x nr,hi,hs]
  change χ (x-nr)*v115Phase _ = χ (x-nr)*v115Phase _
  congr 1
  rw [show lam*(k:ℝ)^2+β*(k:ℝ)+(v23616Bilinear C x (x-nr)+
      (v23616Bilinear C q0 θ*(k:ℝ)^2-((∑ i, ∑ j, (q i*k)*K i j*n j : ℤ):ℝ))) =
      ((lam+v23616Bilinear C q0 θ)*(k:ℝ)^2+β*(k:ℝ)+v23616Bilinear C x (x-nr))-
      ((∑ i, ∑ j, (q i*k)*K i j*n j : ℤ):ℝ) by ring]
  exact v115_phase_period _ _

/-- Genuine infinite lattice sum reindexing at every integer sample. -/
theorem v23823_shift_samples {d : ℕ} (P : ℕ)
    (C : Fin d → Fin d → ℝ) (K : Fin d → Fin d → ℤ)
    (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*C i j)
    (χ : (Fin d → ℝ) → ℂ) (lam β : ℝ) (θ : Fin d → ℝ)
    (q : Fin d → ℤ) (k : ℤ) :
    v116ChartAtom lam β (fun i => θ i+(P:ℝ)*(q i:ℝ)) C χ (k:ℝ) =
    v116ChartAtom (lam+v23616Bilinear C (fun i => (P:ℝ)*(q i:ℝ)) θ)
      β θ C χ (k:ℝ) := by
  rw [v23823_chart_sum,v23823_chart_sum]
  let shift : Fin d → ℤ := fun i => (P:ℤ)*q i*k
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun n => n+shift
      invFun := fun n => n-shift
      left_inv := fun n => add_sub_cancel_right n shift
      right_inv := fun n => sub_add_cancel n shift }
  let F := v23823Term C χ lam β (k:ℝ) (fun i => (θ i+(P:ℝ)*(q i:ℝ))*(k:ℝ))
  change (∑' n, F n) = _
  calc
    _ = ∑' n, F (e n) := (e.tsum_eq F).symm
    _ = _ := by
      apply tsum_congr
      intro n
      exact v23823_shift_term P C K hK χ lam β θ _ q k n (fun _ => rfl)

/-- Integer changes to the ordinary quadratic and linear coefficients
are invisible at integer samples. -/
theorem v23823_phase_samples {d : ℕ} (C : Fin d → Fin d → ℝ)
    (χ : (Fin d → ℝ) → ℂ) (θ : Fin d → ℝ) (lam β : ℝ)
    (a b k : ℤ) :
    v116ChartAtom (lam-(a:ℝ)) (β-(b:ℝ)) θ C χ (k:ℝ) =
      v116ChartAtom lam β θ C χ (k:ℝ) := by
  unfold v116ChartAtom
  congr 1
  rw [show (lam-(a:ℝ))*(k:ℝ)^2+(β-(b:ℝ))*(k:ℝ) =
      lam*(k:ℝ)^2+β*(k:ℝ)-((a*k^2+b*k:ℤ):ℝ) by push_cast; ring]
  exact v115_phase_period _ _

/-- Actual chart with the bounded parameters of p.25. Only frequencies
are changed: matrix, amplitude, dimension and constant phase are fixed. -/
def v23823ReducedChart (a : V228Chart) (P : ℕ) : V228Chart :=
  let θ0 := fun i => v23823Rem (P:ℝ) (a.θ i)
  let q0 := fun i => (P:ℝ)*(⌊a.θ i/(P:ℝ)⌋:ℝ)
  let lam0 := a.lam+v23616Bilinear (fun i j => (a.C i j:ℝ)) q0 θ0
  { a with θ := θ0, lam := v23823Rem 1 lam0, β := v23823Rem 1 a.β }

theorem v23823_reduced_bounds (a : V228Chart) (P : ℕ) (hP : 0 < P) :
    0 ≤ (v23823ReducedChart a P).lam ∧ (v23823ReducedChart a P).lam < 1 ∧
    0 ≤ (v23823ReducedChart a P).β ∧ (v23823ReducedChart a P).β < 1 ∧
    ∀ i, 0 ≤ (v23823ReducedChart a P).θ i ∧ (v23823ReducedChart a P).θ i < (P:ℝ) := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  exact ⟨v23823_rem_nonneg 1 _ (by norm_num),v23823_rem_lt 1 _ (by norm_num),
    v23823_rem_nonneg 1 _ (by norm_num),v23823_rem_lt 1 _ (by norm_num),
    fun i => ⟨v23823_rem_nonneg P _ hp,v23823_rem_lt P _ hp⟩⟩

/-- The original Gevrey budget is unchanged by frequency reduction. -/
theorem v23823_reduced_complexity (a : V228Chart) (P : ℕ) (c0 H : ℝ) :
    (v23823ReducedChart a P).complexity c0 H ↔ a.complexity c0 H := by
  rfl

/-- The reduced chart is exactly equal at every integer, regardless of
the size of the original real oscillation coefficients. -/
theorem v23823_reduced_samples (a : V228Chart) (P : ℕ)
    (K : Fin a.d → Fin a.d → ℤ)
    (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*(a.C i j:ℝ)) (k : ℤ) :
    (v23823ReducedChart a P).eval (k:ℝ) = a.eval (k:ℝ) := by
  let θ0 := fun i : Fin a.d => v23823Rem (P:ℝ) (a.θ i)
  let q := fun i : Fin a.d => ⌊a.θ i/(P:ℝ)⌋
  let C := fun i j => (a.C i j:ℝ)
  let lam0 := a.lam+v23616Bilinear C (fun i => (P:ℝ)*(q i:ℝ)) θ0
  have ht : (fun i => θ0 i+(P:ℝ)*(q i:ℝ)) = a.θ := by
    funext i; dsimp [θ0,q,v23823Rem]; ring
  have hs := v23823_shift_samples P C K hK a.χ a.lam a.β θ0 q k
  rw [ht] at hs
  have hp := v23823_phase_samples C a.χ θ0 lam0 a.β ⌊lam0⌋ ⌊a.β⌋ k
  unfold V228Chart.eval
  change a.phase * v116ChartAtom (v23823Rem 1 lam0) (v23823Rem 1 a.β) θ0 C a.χ (k:ℝ) = _
  simp only [v23823Rem,div_one,one_mul]
  rw [hp]
  exact congrArg (fun z => a.phase*z) hs.symm

/-- Global boundedness of the original implies the samplewise bound
needed by interpolation. Global boundedness of the reduced chart is
not asserted. -/
theorem v23823_reduced_sample_bound (a : V228Chart) (P : ℕ)
    (K : Fin a.d → Fin a.d → ℤ)
    (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*(a.C i j:ℝ))
    (ha : a.bounded) (k : ℤ) : ‖(v23823ReducedChart a P).eval (k:ℝ)‖ ≤ 1 := by
  rw [v23823_reduced_samples a P K hK]
  exact ha _

/-- Support of the enlarged amplitude: if the original shifted
amplitude is supported in radius R and the cutoff restricts h to [0,1],
then the horizontal coordinates have radius R+P. -/
theorem v23823_lift_support {d : ℕ} (w θ : Fin d → ℝ) (h R P : ℝ)
    (hP : 0 ≤ P) (hh : |h| ≤ 1) (ht : ∀ i, |θ i| ≤ P)
    (hw : ∀ i, |w i-θ i*h| ≤ R) : ∀ i, |w i| ≤ R+P := by
  intro i
  have hm : |θ i*h| ≤ P := by
    rw [abs_mul]
    calc
      _ ≤ P*1 := mul_le_mul (ht i) hh (abs_nonneg _) hP
      _ = P := mul_one P
  calc
    |w i| = |(w i-θ i*h)+θ i*h| := by congr 1 <;> ring
    _ ≤ |w i-θ i*h|+|θ i*h| := abs_add_le _ _
    _ ≤ R+P := add_le_add (hw i) hm

end
end OpenAI086

#print axioms OpenAI086.v23823_rem_nonneg
#print axioms OpenAI086.v23823_rem_lt
#print axioms OpenAI086.v23823_chart_sum
#print axioms OpenAI086.v23823_bilin_scale
#print axioms OpenAI086.v23823_shift_term
#print axioms OpenAI086.v23823_shift_samples
#print axioms OpenAI086.v23823_phase_samples
#print axioms OpenAI086.v23823_reduced_bounds
#print axioms OpenAI086.v23823_reduced_complexity
#print axioms OpenAI086.v23823_reduced_samples
#print axioms OpenAI086.v23823_reduced_sample_bound
#print axioms OpenAI086.v23823_lift_support
