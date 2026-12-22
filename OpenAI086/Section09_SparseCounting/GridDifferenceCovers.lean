import OpenAI086.Compat
import OpenAI086.Section09_SparseCounting.GridClosure

/-! V148: turn the already constructed real difference covers into the
finite neighborhoods used by the actual additive-growth theorem. -/
namespace OpenAI086

def V148OnGrid (h x : ℝ) : Prop := ∃ k : ℤ, x = h*(k:ℝ)

theorem v148_round_on_grid (h x : ℝ) : V148OnGrid h (v123Round h x) := by
  refine ⟨6*Int.floor (x/(6*h)),?_⟩
  unfold v123Round
  push_cast
  ring

theorem v148_grid_sub (h a b : ℝ) (ha : V148OnGrid h a) (hb : V148OnGrid h b) :
    V148OnGrid h (a-b) := by
  obtain ⟨k,rfl⟩ := ha
  obtain ⟨m,rfl⟩ := hb
  refine ⟨k-m,?_⟩
  push_cast
  ring

theorem v148_grid_shift {d : ℕ} (h : ℝ) (ζ : Fin d → ℝ)
    (hz : ∀ j, V148OnGrid h (ζ j)) (n : Fin d → ℤ) : V148OnGrid h (6*v116Shift n ζ) := by
  classical
  choose k hk using hz
  refine ⟨6*∑ j, n j*k j,?_⟩
  push_cast
  unfold v116Shift
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hk j]
  ring

theorem v148_diff_grid (h : ℝ) (A : Finset ℝ) (hA : ∀ a ∈ A, V148OnGrid h a) :
    ∀ x ∈ v133Diff A, V148OnGrid h x := by
  classical
  intro x hx
  obtain ⟨a,ha,b,hb,he⟩ := (v120_mem_sumset A (A.image Neg.neg) x).mp hx
  obtain ⟨c,hc,hcb⟩ := Finset.mem_image.mp hb
  have hx' : x=a-c := by rw [he,← hcb]; ring
  rw [hx']
  exact v148_grid_sub h a c (hA a ha) (hA c hc)

/-- An integral shift plus an actual grid error lies in the finite box. -/
theorem v148_paperU_intro {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ) (N K t : ℤ)
    (n : Fin d → ℤ) (k : ℤ) (hn : ∀ j, |n j| ≤ t*N) (hk : |k| ≤ t*K) :
    6*v116Shift n ζ+h*(k:ℝ) ∈ v127PaperU ζ h N K t := by
  classical
  unfold v127PaperU v127U
  apply Finset.mem_image.mpr
  refine ⟨Fin.cases k n,(v127_mem_box _ _ _).mpr ?_,?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hk
    · simpa using hn i
  · simp [v127Linear,Fin.sum_univ_succ,v116Shift,Finset.mul_sum] <;> ring

/-- The difference of two real-neighborhood witnesses is in the finite
U(2), provided the difference and frequencies lie on the grid. The
residual need not be rounded separately: it is already a grid point. -/
theorem v148_real_difference_finite {d : ℕ} (ζ : Fin d → ℝ) (h B W x : ℝ)
    (hh : 0 < h) (hz : ∀ j, V148OnGrid h (ζ j)) (hx : V148OnGrid h x)
    (N K : ℤ) (hN : B ≤ (N:ℝ)) (hK : W ≤ h*(K:ℝ))
    (u v : ℝ) (hu : u ∈ v118Neighborhood ζ B W) (hv : v ∈ v118Neighborhood ζ B W)
    (he : x=u-v) : x ∈ v127PaperU ζ h N K 2 := by
  obtain ⟨n,hn,a,ha,heu⟩ := hu
  obtain ⟨m,hm,b,hb,hev⟩ := hv
  let p : Fin d → ℤ := fun j => n j-m j
  have hp : ∀ j, |p j| ≤ 2*N := by
    intro j
    have ht : |(p j:ℝ)| ≤ 2*(N:ℝ) := by
      dsimp [p]
      push_cast
      linarith [v24_abs_sub_le (n j:ℝ) (m j:ℝ),hn j,hm j]
    exact_mod_cast ht
  have hshift : v116Shift p ζ = v116Shift n ζ-v116Shift m ζ := by
    simp only [p,v116Shift,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  have hex : x-6*v116Shift p ζ=a-b := by rw [he,heu,hev,hshift]; ring
  obtain ⟨k,hk⟩ := v148_grid_sub h x (6*v116Shift p ζ) hx (v148_grid_shift h ζ hz p)
  have hkb : |k| ≤ 2*K := by
    have ht : h*|(k:ℝ)| ≤ h*(2*(K:ℝ)) := by
      have hh' : |h*(k:ℝ)| ≤ 2*W := by
        rw [← hk,hex]
        linarith [v24_abs_sub_le a b]
      rw [abs_mul,abs_of_pos hh] at hh'
      linarith
    have ht' := (mul_le_mul_left hh).mp ht
    exact_mod_cast ht'
  have hx' : x=6*v116Shift p ζ+h*(k:ℝ) := by linarith
  rw [hx']
  exact v148_paperU_intro ζ h N K 2 p k hp hkb

/-- Upgrade every actual difference of a covered set using the existing
packing centers, without increasing their cardinality. -/
theorem v148_real_cover_finite {d : ℕ} (ζ : Fin d → ℝ) (h B W : ℝ)
    (hh : 0 < h) (hz : ∀ j, V148OnGrid h (ζ j)) (A P : Finset ℝ)
    (hA : ∀ a ∈ A, V148OnGrid h a) (hP : P ⊆ v133Diff A)
    (N K : ℤ) (hN : B ≤ (N:ℝ)) (hK : W ≤ h*(K:ℝ))
    (hcover : ∀ x ∈ v133Diff A, ∃ y ∈ P, ∃ u ∈ v118Neighborhood ζ B W,
      ∃ v ∈ v118Neighborhood ζ B W, x-y=u-v) :
    v133Diff A ⊆ v120Sumset P (v127PaperU ζ h N K 2) := by
  intro x hx
  obtain ⟨y,hy,u,hu,v,hv,he⟩ := hcover x hx
  have hg := v148_diff_grid h A hA
  have hd := v148_grid_sub h x y (hg x hx) (hg y (hP hy))
  exact (v120_mem_sumset _ _ _).mpr ⟨y,hy,x-y,
    v148_real_difference_finite ζ h B W (x-y) hh hz hd N K hN hK u v hu hv he,by ring⟩

/-- Integrated per-block theorem on the rounded record. The existing
residual graph construction now yields the finite covers needed by Z_i. -/
theorem v148_grid_block_covers {d : ℕ} (D : V116ProgressionData d) (Cres h : ℝ)
    (H : V116SparseHypotheses D Cres) (hc : 0 < Cres) (G : V147GridBudget D h)
    (S : Finset ℤ) (hS : S ⊆ D.scales) (i j k l : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (κ r : ℝ) (hκ : 0 < κ) (hr : 0 ≤ r) (hR : ∀ s ∈ S, D.radius s ≤ r)
    (N K : ℤ) (hN : 24*D.B ≤ (N:ℝ)) (hK : 8*D.ν*r ≤ h*(K:ℝ)) :
    let E := v147GridData D h
    ∃ (pieces : List (Finset ℝ)) (R : Finset ℝ), R ⊆ E.labels i ∧
      (∑ s ∈ S, ((v124Restrict E (fun _ a => a i ∈ R)).count s:ℝ)) ≤ κ*E.M^2 ∧
      (∀ A ∈ pieces, A ⊆ E.labels i ∧ ∃ P : Finset ℝ,
        (P.card:ℝ) ≤ E.M^4/((κ/E.L)^5*E.M^3/(8*1600^2)) ∧
        v133Diff A ⊆ v120Sumset P (v127PaperU E.zeta h N K 2)) ∧
      (∀ a ∈ E.labels i, a ∈ R ∨ ∃ A ∈ pieces, a ∈ A) ∧
      (pieces.length:ℝ)*((κ/E.L)*E.M/5) ≤ E.M := by
  classical
  dsimp only
  let E := v147GridData D h
  have HE := v147_grid_hypotheses D Cres h H hc G
  obtain ⟨ps,R,hRsub,hm,hps,hcov,hbudget⟩ := v134_block_covers E (Cres/4) HE S hS i j k l
    hi hj hk hij hik hjk hli hlj hlk κ r hκ hr hR
  refine ⟨ps,R,hRsub,hm,?_,hcov,hbudget⟩
  intro A hA
  obtain ⟨hsub,P,hP,hcard,hcover⟩ := hps A hA
  refine ⟨hsub,P,hcard,?_⟩
  apply v148_real_cover_finite E.zeta h (24*E.B) (4*E.ν*r) G.positive
    (fun j => v148_round_on_grid h (D.zeta j)) A P ?_ hP N K hN ?_ hcover
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (show a ∈ (D.labels i).image (v123Round h) from hsub ha)
    exact v148_round_on_grid h x
  · change 4*(2*D.ν)*r ≤ h*(K:ℝ)
    nlinarith only [hK]

end OpenAI086
