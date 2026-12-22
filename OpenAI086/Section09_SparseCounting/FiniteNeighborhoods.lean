import OpenAI086.Section09_SparseCounting.RangeAccounting

/-! V127: finite neighborhoods on a common real grid. A neighborhood is
an image of an integer box, not a continuous interval or a presumed
finite set. Overlapping lattice images are allowed. -/
namespace OpenAI086

noncomputable def v127Box {n : ℕ} (w : Fin n → ℤ) (t : ℤ) : Finset (Fin n → ℤ) := by
  classical
  exact Fintype.piFinset (fun j => Finset.Icc (-(t*w j)) (t*w j))

theorem v127_mem_box {n : ℕ} (w : Fin n → ℤ) (t : ℤ) (x : Fin n → ℤ) :
    x ∈ v127Box w t ↔ ∀ j, |x j| ≤ t*w j := by
  classical
  unfold v127Box
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc,abs_le]

noncomputable def v127Linear {n : ℕ} (lam : Fin n → ℝ) (x : Fin n → ℤ) : ℝ :=
  ∑ j, (x j:ℝ)*lam j

noncomputable def v127U {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ) (t : ℤ) : Finset ℝ := by
  classical
  exact (v127Box w t).image (v127Linear lam)

/-- Paper neighborhood: first coordinate is the scalar grid coordinate;
all remaining coordinates have horizontal width N and weight 6ζ. -/
noncomputable def v127PaperU {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ) (N K t : ℤ) : Finset ℝ :=
  v127U (Fin.cases K (fun _ : Fin d => N)) (Fin.cases h (fun j : Fin d => 6*ζ j)) t

theorem v127_zero {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ) (t : ℤ)
    (ht : 0 ≤ t) (hw : ∀ j, 0 ≤ w j) : (0:ℝ) ∈ v127U w lam t := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨fun _ => 0, (v127_mem_box w t _).mpr ?_, ?_⟩
  · intro j
    simpa using mul_nonneg ht (hw j)
  · simp [v127Linear]

theorem v127_neg {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ) (t : ℤ)
    (a : ℝ) (ha : a ∈ v127U w lam t) : -a ∈ v127U w lam t := by
  classical
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  refine Finset.mem_image.mpr ⟨fun j => -x j,(v127_mem_box w t _).mpr ?_,?_⟩
  · intro j
    simpa only [abs_neg] using (v127_mem_box w t x).mp hx j
  · simp [v127Linear,Finset.sum_neg_distrib]

theorem v127_add {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ) (s t : ℤ)
    (a b : ℝ) (ha : a ∈ v127U w lam s) (hb : b ∈ v127U w lam t) :
    a+b ∈ v127U w lam (s+t) := by
  classical
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  refine Finset.mem_image.mpr ⟨fun j => x j+y j,(v127_mem_box w (s+t) _).mpr ?_,?_⟩
  · intro j
    have h1 := (v127_mem_box w s x).mp hx j
    have h2 := (v127_mem_box w t y).mp hy j
    exact (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add h1 h2)
  · simp only [v127Linear,Int.cast_add,add_mul,Finset.sum_add_distrib]

/-- One integer interval is covered by the translates centered at a*k
for -t ≤ k ≤ t. The zero-width case is included. -/
theorem v127_interval_split (a t x : ℤ) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hx : |x| ≤ t*a) : ∃ k r : ℤ, |k| ≤ t ∧ |r| ≤ a ∧ x = a*k+r := by
  by_cases hz : a = 0
  · subst a
    simp at hx
    exact ⟨0,0,by simpa using ht,by simp,by simp [hx]⟩
  have ha' : 0 < (a:ℝ) := by
    have hp : 0 < a := by omega
    exact_mod_cast hp
  let k := Int.floor ((x:ℝ)/(a:ℝ))
  have hx' : |(x:ℝ)| ≤ (t:ℝ)*(a:ℝ) := by exact_mod_cast hx
  have hlow := (le_div_iff₀ ha').mp (Int.floor_le ((x:ℝ)/(a:ℝ)))
  have hhigh := (div_lt_iff₀ ha').mp (Int.lt_floor_add_one ((x:ℝ)/(a:ℝ)))
  have hk1 : -t ≤ k := by
    apply Int.le_floor.mpr
    apply (le_div_iff₀ ha').mpr
    push_cast
    linarith [(abs_le.mp hx').1]
  have hk2 : k ≤ t := by
    have hh : (k:ℝ) ≤ (t:ℝ) := by
      apply (mul_le_mul_right ha').mp
      exact hlow.trans (abs_le.mp hx').2
    exact_mod_cast hh
  refine ⟨k,x-a*k,abs_le.mpr ⟨hk1,hk2⟩,?_,by ring⟩
  have hr : |(x:ℝ)-(a:ℝ)*(k:ℝ)| ≤ (a:ℝ) := by
    rw [abs_le]
    dsimp [k]
    constructor <;> nlinarith only [hlow,hhigh,ha']
  exact_mod_cast hr

/-- Actual dilation cover, with at most (2t+1)^n centers. No injectivity
of the linear image is assumed. This is the finite grid cover on p.85. -/
theorem v127_dilation_cover {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (t : ℕ) (hw : ∀ j, 0 ≤ w j) :
    ∃ C : Finset ℝ, C.card ≤ (2*t+1)^n ∧
      v127U w lam (t:ℤ) ⊆ v120Sumset C (v127U w lam 1) := by
  classical
  let C := v127U (fun _ : Fin n => 1) (fun j => (w j:ℝ)*lam j) (t:ℤ)
  refine ⟨C,?_,?_⟩
  · calc
      C.card ≤ (v127Box (fun _ : Fin n => 1) (t:ℤ)).card := Finset.card_image_le
      _ = (2*t+1)^n := by
        unfold v127Box
        rw [Fintype.card_piFinset]
        have he : (Finset.Icc (-(t:ℤ)) (t:ℤ)).card = 2*t+1 := by rw [Int.card_Icc]; omega
        simp [he]
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hs : ∀ j, ∃ k r : ℤ, |k| ≤ (t:ℤ) ∧ |r| ≤ w j ∧ x j = w j*k+r :=
      fun j => v127_interval_split (w j) t (x j) (hw j) (by positivity) ((v127_mem_box w _ x).mp hx j)
    choose k r hk hr he using hs
    refine (v120_mem_sumset C (v127U w lam 1) _).mpr ⟨v127Linear (fun j => (w j:ℝ)*lam j) k,?_,v127Linear lam r,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨k,(v127_mem_box _ _ k).mpr (by simpa using hk),rfl⟩
    · exact Finset.mem_image.mpr ⟨r,(v127_mem_box _ _ r).mpr (by simpa using hr),rfl⟩
    · unfold v127Linear
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [he j]
      push_cast
      ring

/-- The dilation cover gives the polynomial cardinal growth bound. -/
theorem v127_dilation_card {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (t : ℕ) (hw : ∀ j, 0 ≤ w j) :
    (v127U w lam (t:ℤ)).card ≤ (2*t+1)^n*(v127U w lam 1).card := by
  obtain ⟨C,hC,hsub⟩ := v127_dilation_cover w lam t hw
  calc
    _ ≤ (v120Sumset C (v127U w lam 1)).card := Finset.card_le_card hsub
    _ ≤ (C.product (v127U w lam 1)).card := Finset.card_image_le
    _ ≤ _ := by rw [Finset.card_product]; exact Nat.mul_le_mul_right _ hC

/-- Select an odd small-growth scale, once the elementary numerical
cutoff (4N+3)^n ≤ 2^N is established. This premise is explicit. -/
theorem v127_odd_small_growth {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (N : ℕ) (hN : 0 < N) (hw : ∀ j, 0 ≤ w j)
    (hcut : (4*N+3)^n ≤ 2^N) :
    ∃ j < N, ((v127U w lam (2*(j:ℤ)+3)).card:ℝ) ≤
      2*((v127U w lam (2*(j:ℤ)+1)).card:ℝ) := by
  let a : ℕ → ℝ := fun j => (v127U w lam (2*(j:ℤ)+1)).card
  have h0 : 0 < a 0 := by
    have hz := v127_zero w lam 1 (by norm_num) hw
    have hh := Finset.card_pos.mpr (show (v127U w lam 1).Nonempty from ⟨0,hz⟩)
    simpa [a] using (show 0 < ((v127U w lam 1).card:ℝ) by exact_mod_cast hh)
  have hc := v127_dilation_card w lam (2*N+1) hw
  have hc' : (v127U w lam (2*(N:ℤ)+1)).card ≤ 2^N*(v127U w lam 1).card := by
    have hh : (2*(2*N+1)+1)^n = (4*N+3)^n := by congr 1 <;> omega
    rw [hh] at hc
    have h := hc.trans (Nat.mul_le_mul_right _ hcut)
    simpa using h
  have hcap : a N ≤ (2:ℝ)^N*a 0 := by
    dsimp [a]
    simp only [Int.cast_ofNat,zero_mul, mul_zero,zero_add]
    exact_mod_cast hc'
  obtain ⟨j,hj,hg⟩ := v120_small_growth a N h0 hN hcap
  refine ⟨j,hj,?_⟩
  have he : (2*((j+1:ℕ):ℤ)+1) = 2*(j:ℤ)+3 := by push_cast; ring
  simpa [a,he] using hg

/-- A quadratic search length suffices; the exponential loss is used
only to find one small-growth radius. -/
theorem v127_numeric_cutoff (d : ℕ) :
    (4*(50*(d+1)^2)+3)^(d+1) ≤ 2^(50*(d+1)^2) := by
  have h : ∀ k : ℕ, 200*(k+1)^2+3 ≤ 2^(50*(k+1)) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      calc
        _ ≤ 4*(200*(k+1)^2+3) := by nlinarith
        _ ≤ 4*2^(50*(k+1)) := Nat.mul_le_mul_left 4 ih
        _ ≤ 2^50*2^(50*(k+1)) := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by rw [← pow_add]; congr 1 <;> omega
  have hh : 4*(50*(d+1)^2)+3 ≤ 2^(50*(d+1)) := by simpa [show 4*(50*(d+1)^2)+3=200*(d+1)^2+3 by ring] using h d
  calc
    _ ≤ (2^(50*(d+1)))^(d+1) := pow_le_pow_left₀ (by positivity) hh _
    _ = _ := by rw [← pow_mul]; congr 1 <;> ring

/-- The odd radius is at most 100(d+1)^2, as required by p.85. -/
theorem v127_paper_small_growth {d : ℕ} (w : Fin (d+1) → ℤ)
    (lam : Fin (d+1) → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ H : ℕ, 1 ≤ H ∧ H ≤ 100*(d+1)^2 ∧
      ((v127U w lam ((H:ℤ)+2)).card:ℝ) ≤ 2*((v127U w lam H).card:ℝ) := by
  obtain ⟨j,hj,hg⟩ := v127_odd_small_growth w lam (50*(d+1)^2) (by positivity) hw (v127_numeric_cutoff d)
  refine ⟨2*j+1,by omega,?_,?_⟩
  · omega
  · push_cast
    convert hg using 2 <;> ring

end OpenAI086
