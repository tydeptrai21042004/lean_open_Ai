import OpenAI086.Section09_SparseCounting.OccurrenceIntegration

/-! V138–V140: construct Z=A+U(H), derive its expansion from a
finite difference cover, and actually select the minimal-growth subset.
Anchor separation and the finite difference-cover reserve remain
inputs to this local theorem; they must come from the four ranges. -/
namespace OpenAI086

/-- The actual anchor sumset has product cardinality. -/
theorem v138_anchor_sumset_card {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (h : ℤ) (A : Finset ℝ)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a-b ∉ v127U w lam (h+h)) :
    (v120Sumset A (v127U w lam h)).card = A.card*(v127U w lam h).card := by
  classical
  unfold v120Sumset
  rw [Finset.card_image_iff.mpr ?_,Finset.card_product]
  intro p hp q hq he
  have hp' := Finset.mem_product.mp (show p ∈ A.product (v127U w lam h) from hp)
  have hq' := Finset.mem_product.mp (show q ∈ A.product (v127U w lam h) from hq)
  have ha : p.1=q.1 := by
    by_contra hn
    apply hsep p.1 hp'.1 q.1 hq'.1 hn
    have hu := v127_add w lam h h q.2 (-p.2) hq'.2 (v127_neg w lam h _ hp'.2)
    rw [show p.1-q.1=q.2+(-p.2) by linarith]
    exact hu
  exact Prod.ext ha (by linarith)

/-- The finite difference cover gives Z-B ⊆ P+U(H+2). -/
theorem v138_expansion_cover {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (h : ℤ) (A B P : Finset ℝ) (hAB : A ⊆ B)
    (hcover : v133Diff B ⊆ v120Sumset P (v127U w lam 2)) :
    v120Sumset (v120Sumset A (v127U w lam h)) (B.image Neg.neg) ⊆
      v120Sumset P (v127U w lam (h+2)) := by
  classical
  intro x hx
  obtain ⟨z,hz,b',hb',he⟩ := (v120_mem_sumset _ _ _).mp hx
  obtain ⟨a,ha,u,hu,hez⟩ := (v120_mem_sumset _ _ _).mp hz
  obtain ⟨b,hb,heb⟩ := Finset.mem_image.mp hb'
  have hd : a-b ∈ v133Diff B := (v120_mem_sumset _ _ _).mpr
    ⟨a,hAB ha,-b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,by ring⟩
  obtain ⟨p,hp,v,hv,hdp⟩ := (v120_mem_sumset _ _ _).mp (hcover hd)
  exact (v120_mem_sumset _ _ _).mpr ⟨p,hp,u+v,v127_add w lam h 2 u v hu hv,by linarith⟩

/-- The exact small-growth ratio required for the actual Z set. -/
theorem v138_Z_growth {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (h : ℤ) (A B P : Finset ℝ) (hAB : A ⊆ B)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a-b ∉ v127U w lam (h+h))
    (hcover : v133Diff B ⊆ v120Sumset P (v127U w lam 2))
    (hg : ((v127U w lam (h+2)).card:ℝ) ≤ 2*(v127U w lam h).card)
    (r : ℝ) (hr : 0 ≤ r) (hP : 2*(P.card:ℝ) ≤ r*(A.card:ℝ)) :
    ((v120Sumset (v120Sumset A (v127U w lam h)) (B.image Neg.neg)).card:ℝ) ≤
      r*((v120Sumset A (v127U w lam h)).card:ℝ) := by
  classical
  have hc := Finset.card_le_card (v138_expansion_cover w lam h A B P hAB hcover)
  have hprod : (v120Sumset P (v127U w lam (h+2))).card ≤ P.card*(v127U w lam (h+2)).card := by
    unfold v120Sumset
    exact Finset.card_image_le.trans (by rw [Finset.card_product])
  calc
    _ ≤ (P.card:ℝ)*(v127U w lam (h+2)).card := by exact_mod_cast hc.trans hprod
    _ ≤ (P.card:ℝ)*(2*(v127U w lam h).card) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (2*(P.card:ℝ))*(v127U w lam h).card := by ring
    _ ≤ (r*(A.card:ℝ))*(v127U w lam h).card := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by rw [v138_anchor_sumset_card w lam h A hsep,Nat.cast_mul]; ring

/-- Negation commutes with iterated finite sumsets. -/
theorem v139_neg_iter_sum (B : Finset ℝ) (m : ℕ) :
    v120IterSum (B.image Neg.neg) m = (v120IterSum B m).image Neg.neg := by
  classical
  induction m with
  | zero => simp [v120IterSum]
  | succ m ih =>
    simp only [v120IterSum,ih]
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,b,hb,he⟩ := (v120_mem_sumset _ _ _).mp hx
      obtain ⟨a',ha',haa⟩ := Finset.mem_image.mp ha
      obtain ⟨b',hb',hbb⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨a'+b',(v120_mem_sumset _ _ _).mpr ⟨a',ha',b',hb',rfl⟩,by linarith⟩
    · intro hx
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hx
      obtain ⟨a,ha,b,hb,hz'⟩ := (v120_mem_sumset _ _ _).mp hz
      exact (v120_mem_sumset _ _ _).mpr ⟨-a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,
        -b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,by linarith⟩

/-- Instantiate minimal growth on the actual Z=A+U(H). All m-fold
negative sumset bounds and covers follow from the same chosen X. -/
theorem v139_actual_sumset_covers {n : ℕ} (w : Fin n → ℤ) (lam : Fin n → ℝ)
    (h : ℤ) (A B P : Finset ℝ) (M r : ℝ) (hM : 0 < M) (hr : 0 ≤ r)
    (hA : A.Nonempty) (hAM : (A.card:ℝ) ≤ M) (hh : 0 ≤ h) (hw : ∀ j, 0 ≤ w j)
    (hAB : A ⊆ B) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a-b ∉ v127U w lam (h+h))
    (hcover : v133Diff B ⊆ v120Sumset P (v127U w lam 2))
    (hg : ((v127U w lam (h+2)).card:ℝ) ≤ 2*(v127U w lam h).card)
    (hP : 2*(P.card:ℝ) ≤ r*(A.card:ℝ)) :
    ∃ X Y : Finset ℝ, X.Nonempty ∧ X ⊆ v120Sumset A (v127U w lam h) ∧ Y ⊆ X ∧
      (X.card:ℝ) ≤ M*(Y.card:ℝ) ∧
      (∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ v127U w lam (h+h)) ∧
      (∀ m : ℕ, ((v120Sumset X ((v120IterSum B m).image Neg.neg)).card:ℝ) ≤ r^m*(X.card:ℝ)) ∧
      (∀ m : ℕ, ∃ C : Finset ℝ, C ⊆ v120IterSum B m ∧ (C.card:ℝ) ≤ r^m*M ∧
        v120IterSum B m ⊆ v120Sumset C (v127U w lam (h+h))) := by
  classical
  let Z := v120Sumset A (v127U w lam h)
  let Bn := B.image Neg.neg
  have hZ : Z.Nonempty := by
    obtain ⟨a,ha⟩ := hA
    exact ⟨a,(v120_mem_sumset _ _ _).mpr ⟨a,ha,0,v127_zero w lam h hh hw,by ring⟩⟩
  obtain ⟨X,hXZ,hX,hmin⟩ := v120_minimal_growth Z Bn hZ
  let rX : ℝ := ((v120Sumset X Bn).card:ℝ)/(X.card:ℝ)
  have hrX : 0 ≤ rX := by dsimp [rX]; positivity
  have hXp : 0 < (X.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  have heq : ((v120Sumset X Bn).card:ℝ)=rX*(X.card:ℝ) := by
    dsimp [rX]; field_simp [hXp.ne']
  have hZp : 0 < (Z.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hZ
  have hrle : rX ≤ r := (mul_le_mul_right hZp).mp ((hmin Z (fun _ h => h)).trans
    (v138_Z_growth w lam h A B P hAB hsep hcover hg r hr hP))
  obtain ⟨a,ha,Y,hY,hYa,hsize⟩ := v128_anchor_piece A (v127U w lam h) X hX hXZ
  have hYM : (X.card:ℝ) ≤ M*(Y.card:ℝ) := hsize.trans
    (mul_le_mul_of_nonneg_right hAM (by positivity))
  have hdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ v127U w lam (h+h) := by
    intro y hy z hz
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (hYa hy)
    obtain ⟨v,hv,hf⟩ := Finset.mem_image.mp (hYa hz)
    rw [show y-z=u+(-v) by linarith]
    exact v127_add w lam h h u (-v) hu (v127_neg w lam h v hv)
  have hgrowth : ∀ m : ℕ, ((v120Sumset X ((v120IterSum B m).image Neg.neg)).card:ℝ) ≤ r^m*(X.card:ℝ) := by
    intro m
    rw [← v139_neg_iter_sum]
    exact (v120_growth_powers X Bn rX hrX heq (fun C hC => hmin C (hC.trans hXZ)) m).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrX hrle m) (by positivity))
  refine ⟨X,Y,hX,hXZ,hY,hYM,hdiff,hgrowth,?_⟩
  intro m
  exact v128_sumset_cover X Y B (v127U w lam (h+h)) m r M hX hM hY hYM
    (v127_zero w lam _ (by omega) hw) (v127_neg w lam _) hdiff (hgrowth m) hr

end OpenAI086
