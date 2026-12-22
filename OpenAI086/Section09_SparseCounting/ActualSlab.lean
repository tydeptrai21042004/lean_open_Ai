import OpenAI086.Section09_SparseCounting.NeighborhoodReserves
import OpenAI086.Section09_SparseCounting.TranslatorSelection

/-! V201: construct the slab on p.86 and discharge the local-fiber
collision premise in v140_fiber_cover. The scale/width inequalities are
explicit; they must ultimately be obtained from the ordered blocks. -/
namespace OpenAI086

/-- Actual finite slab; horizontal witnesses are bounded, rather than
an arbitrary predicate on a supplied set of triples. -/
noncomputable def v201Slab {d : ℕ} (ζ : Fin d → ℝ) (a b c : ℤ)
    (B1 B2 B3 : Finset ℝ) (B W : ℝ) : Finset V140Triple := by
  classical
  exact ((v120IterSum B1 2).product ((v120IterSum B2 2).product (v120IterSum B3 2))).filter
    (fun x => ∃ n : Fin d → ℤ, v116ShiftBound n B ∧
      |(a:ℝ)*x.1+(b:ℝ)*x.2.1+(c:ℝ)*x.2.2+36*v116Shift n ζ| ≤ W)

theorem v201_slab_mem {d : ℕ} (ζ : Fin d → ℝ) (a b c : ℤ)
    (B1 B2 B3 : Finset ℝ) (B W : ℝ) (x : V140Triple) :
    x ∈ v201Slab ζ a b c B1 B2 B3 B W ↔
      x.1 ∈ v120IterSum B1 2 ∧ x.2.1 ∈ v120IterSum B2 2 ∧
      x.2.2 ∈ v120IterSum B3 2 ∧ ∃ n : Fin d → ℤ, v116ShiftBound n B ∧
        |(a:ℝ)*x.1+(b:ℝ)*x.2.1+(c:ℝ)*x.2.2+36*v116Shift n ζ| ≤ W := by
  classical
  simp [v201Slab,Finset.mem_filter,Finset.mem_product,and_assoc]

/-- Uniform real bounds extracted from a finite grid neighborhood.
There is no bound on the actual magnitude of the frequencies. -/
theorem v201_neighborhood_witness {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ)
    (N K t : ℤ) (A E x : ℝ) (hh : 0 ≤ h)
    (hA : ((t*N:ℤ):ℝ) ≤ A) (hE : h*((t*K:ℤ):ℝ) ≤ E)
    (hx : x ∈ v127PaperU ζ h N K t) :
    ∃ n : Fin d → ℤ, ∃ u : ℝ, v116ShiftBound n A ∧ |u| ≤ E ∧
      x = 6*v116Shift n ζ+u := by
  obtain ⟨n,k,hn,hk,he⟩ := v151_paperU_elim ζ h N K t x hx
  refine ⟨n,h*(k:ℝ),?_,?_,he⟩
  · intro j
    have hb : |(n j:ℝ)| ≤ ((t*N:ℤ):ℝ) := by exact_mod_cast hn j
    exact hb.trans hA
  · rw [abs_mul,abs_of_nonneg hh]
    have hb : |(k:ℝ)| ≤ ((t*K:ℤ):ℝ) := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_left hb hh).trans hE

/-- Actual third-coordinate localization for every point of a dependent
fiber of the slab. The first two box witnesses are extracted from the
finite neighborhoods, and the third coefficient is divided in Z. -/
theorem v201_fiber_localization {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ)
    (a b c : ℤ) (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hc : c ≠ 0) (hc3 : |c| ≤ 3)
    (B1 B2 B3 : Finset ℝ) (B W : ℝ) (hB : 0 ≤ B) (hh : 0 ≤ h)
    (N1 K1 t1 N2 K2 t2 : ℤ) (A E : ℝ) (hA : 0 ≤ A)
    (hN1 : ((t1*N1:ℤ):ℝ) ≤ A) (hN2 : ((t2*N2:ℤ):ℝ) ≤ A)
    (hK1 : h*((t1*K1:ℤ):ℝ) ≤ E) (hK2 : h*((t2*K2:ℤ):ℝ) ≤ E)
    (p q z : ℝ)
    (hz : z ∈ v140Fiber (v201Slab ζ a b c B1 B2 B3 B W)
      (v127PaperU ζ h N1 K1 t1) (v127PaperU ζ h N2 K2 t2) p q) :
    ∃ n : Fin d → ℤ, ∃ u : ℝ,
      z = -((a:ℝ)*p+(b:ℝ)*q)/(c:ℝ)+v116Shift n ζ+u ∧
      v116ShiftBound n (36*A+36*B) ∧ |u| ≤ W+6*E := by
  obtain ⟨x,hx,hxp,hxq,heq⟩ := (v140_fiber_mem _ _ _ p q z).mp hz
  obtain ⟨_,_,_,m,hm,hw⟩ := (v201_slab_mem ζ a b c B1 B2 B3 B W x).mp hx
  obtain ⟨n1,u1,hn1,hu1,he1⟩ := v201_neighborhood_witness ζ h N1 K1 t1 A E (x.1-p) hh hN1 hK1 hxp
  obtain ⟨n2,u2,hn2,hu2,he2⟩ := v201_neighborhood_witness ζ h N2 K2 t2 A E (x.2.1-q) hh hN2 hK2 hxq
  let e := (a:ℝ)*x.1+(b:ℝ)*x.2.1+(c:ℝ)*x.2.2+36*v116Shift m ζ
  obtain ⟨n,u,he,hn,hu⟩ := v151_localize_third_bounded ζ a b c ha hb hc hc3
    x.1 x.2.1 x.2.2 p q u1 u2 e A A B E E W n1 n2 m hA hA hB hn1 hn2 hm hu1 hu2 hw
    (by linarith only [he1]) (by linarith only [he2]) rfl
  refine ⟨n,u,?_,?_,?_⟩
  · rw [← heq]; exact he
  · intro j
    exact (hn j).trans_eq (by ring)
  · exact hu.trans_eq (by ring)

/-- Derive the cross-anchor exclusion required by the local packing
lemma. The two fiber values have a common affine center; it cancels.
This is the precise missing connection between V151 and V140. -/
theorem v201_fiber_cross {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i : V116Role) (hi : i ∈ D.core) (R h : ℝ) (hR : ∀ s ∈ S, R ≤ D.radius s)
    (hSig : 0 ≤ D.Sig) (hh : 0 ≤ h)
    (N K t : ℤ) (A E V W center : ℝ)
    (hN : ((t*N:ℤ):ℝ) ≤ A) (hK : h*((t*K:ℤ):ℝ) ≤ E)
    (hQ : 2*V+6*A ≤ D.Q) (hErr : 2*W+E ≤ D.Sig*R)
    (a b p q : ℝ) (ha : a ∈ v136Anchors D S i) (hb : b ∈ v136Anchors D S i) (hab : a ≠ b)
    (n m : Fin d → ℤ) (u v : ℝ) (hn : v116ShiftBound n V) (hm : v116ShiftBound m V)
    (hu : |u| ≤ W) (hv : |v| ≤ W)
    (hp : p = center+v116Shift n D.zeta+u) (hq : q = center+v116Shift m D.zeta+v) :
    a+p-(b+q) ∉ v127PaperU D.zeta h N K t := by
  intro hcoll
  obtain ⟨k,w,hk,hw,he⟩ := v201_neighborhood_witness D.zeta h N K t A E _ hh hN hK hcoll
  let j : Fin d → ℤ := fun r => n r + (-1)*m r + (-6)*k r
  have hj0 := v151_shift_bound_linear 1 (-1) (-6) n m k V V A hn hm hk
  have hj : v116ShiftBound j D.Q := by
    intro r
    exact (hj0 r).trans (by norm_num; linarith only [hQ])
  have hshift : v116Shift j D.zeta = v116Shift n D.zeta-v116Shift m D.zeta-6*v116Shift k D.zeta := by
    unfold j
    rw [v151_shift_linear]
    push_cast
    ring
  have heq : a-b+v116Shift j D.zeta=w-u+v := by rw [hshift]; linarith only [hp,hq,he]
  have hbound : |w-u+v| ≤ 2*W+E := by
    have hsub : |w-u| ≤ |w|+|u| := by
      simpa only [sub_eq_add_neg,abs_neg] using (abs_add_le w (-u))
    linarith only [abs_add_le (w-u) v,hsub,hw,hu,hv]
  have hs := v136_anchor_separated D Cres H S hS i hi R hR hSig a b ha hb hab j hj
  rw [heq] at hs
  exact (not_lt_of_ge (hbound.trans hErr)) hs

/-- Complete local-to-global slab cover from actual anchor sets and the
existing growth witnesses. Unlike v141_slab_cover, this theorem derives
all third-coordinate covers and their cardinality from the annular slab.
Only the upstream growth and numerical reserve inequalities remain. -/
theorem v201_actual_slab_cover {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i : V116Role) (hi : i ∈ D.core) (R h : ℝ) (hR : ∀ s ∈ S, R ≤ D.radius s)
    (hSig : 0 ≤ D.Sig) (hh : 0 ≤ h)
    (a b c : ℤ) (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hc : c ≠ 0) (hc3 : |c| ≤ 3)
    (B1 B2 B3 P1 P2 X Y : Finset ℝ) (B W r ρ c0 A E : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hr : 0 ≤ r) (hρ : 0 < ρ) (hc0 : 0 < c0)
    (N1 K1 t1 N2 K2 t2 N3 K3 t3 : ℤ)
    (ht3 : 0 ≤ t3) (hN3 : 0 ≤ N3) (hK3 : 0 ≤ K3)
    (hn1 : ((t1*N1:ℤ):ℝ) ≤ A) (hn2 : ((t2*N2:ℤ):ℝ) ≤ A)
    (hn3 : ((t3*N3:ℤ):ℝ) ≤ A)
    (hk1 : h*((t1*K1:ℤ):ℝ) ≤ E) (hk2 : h*((t2*K2:ℤ):ℝ) ≤ E)
    (hk3 : h*((t3*K3:ℤ):ℝ) ≤ E)
    (hQ : 2*(36*A+36*B)+6*A ≤ D.Q)
    (hErr : 2*(W+6*E)+E ≤ D.Sig*R)
    (hP1 : (P1.card:ℝ) ≤ r^2*D.M) (hP2 : (P2.card:ℝ) ≤ r^2*D.M)
    (hC1 : v120IterSum B1 2 ⊆ v120Sumset P1 (v127PaperU D.zeta h N1 K1 t1))
    (hC2 : v120IterSum B2 2 ⊆ v120Sumset P2 (v127PaperU D.zeta h N2 K2 t2))
    (hX : X.Nonempty) (hY : Y ⊆ X) (hYM : (X.card:ℝ) ≤ D.M*(Y.card:ℝ))
    (hYdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ v127PaperU D.zeta h N3 K3 t3)
    (hg : ((v120Sumset X ((v120IterSum B3 3).image Neg.neg)).card:ℝ) ≤ r^3*(X.card:ℝ))
    (hAB : v136Anchors D S i ⊆ B3)
    (hcount : c0*ρ*D.M/D.L ≤ ((v136Anchors D S i).card:ℝ)) :
    ∃ C : Finset V140Triple, (C.card:ℝ) ≤ r^7*(D.L/(c0*ρ))*D.M^2 ∧
      ∀ x ∈ v201Slab D.zeta a b c B1 B2 B3 B W, ∃ y ∈ C,
        x.1-y.1 ∈ v127PaperU D.zeta h N1 K1 t1 ∧
        x.2.1-y.2.1 ∈ v127PaperU D.zeta h N2 K2 t2 ∧
        x.2.2-y.2.2 ∈ v127PaperU D.zeta h N3 K3 t3 := by
  classical
  let U := v127PaperU D.zeta h N1 K1 t1
  let V := v127PaperU D.zeta h N2 K2 t2
  let Z := v127PaperU D.zeta h N3 K3 t3
  let slab := v201Slab D.zeta a b c B1 B2 B3 B W
  let K := r^3*D.L/(c0*ρ)
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one H.M_ge
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one H.L_ge
  have hz : (0:ℝ) ∈ Z := by
    unfold Z v127PaperU
    apply v127_zero _ _ _ ht3
    intro j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [hK3,hN3]
  have hneg : ∀ x ∈ Z, -x ∈ Z := by
    intro x hx
    unfold Z v127PaperU at *
    exact v127_neg _ _ _ x hx
  have hloc (p q : ℝ) : ∃ P : Finset ℝ, (P.card:ℝ) ≤ K ∧
      v140Fiber slab U V p q ⊆ v120Sumset P Z := by
    let F := v140Fiber slab U V p q
    have hF : F ⊆ v120IterSum B3 2 := by
      intro z hz
      obtain ⟨x,hx,_,_,he⟩ := (v140_fiber_mem slab U V p q z).mp hz
      rw [← he]
      exact ((v201_slab_mem D.zeta a b c B1 B2 B3 B W x).mp hx).2.2.1
    have hcross : ∀ x ∈ v136Anchors D S i, ∀ y ∈ v136Anchors D S i,
        x ≠ y → ∀ z ∈ F, ∀ w ∈ F, x+z-(y+w) ∉ Z := by
      intro x hx y hy hxy z hz w hw
      obtain ⟨n,u,he,hn,hu⟩ := v201_fiber_localization D.zeta h a b c ha hb hc hc3
        B1 B2 B3 B W hB hh N1 K1 t1 N2 K2 t2 A E hA hn1 hn2 hk1 hk2 p q z hz
      obtain ⟨m,v,hf,hm,hv⟩ := v201_fiber_localization D.zeta h a b c ha hb hc hc3
        B1 B2 B3 B W hB hh N1 K1 t1 N2 K2 t2 A E hA hn1 hn2 hk1 hk2 p q w hw
      exact v201_fiber_cross D Cres gap H S hS i hi R h hR hSig hh
        N3 K3 t3 A E (36*A+36*B) (W+6*E) (-((a:ℝ)*p+(b:ℝ)*q)/(c:ℝ))
        hn3 hk3 hQ hErr x y z w hx hy hxy n m u v hn hm hu hv he hf
    obtain ⟨P,_,hp,hcov⟩ := v140_fiber_cover F (v136Anchors D S i) B3 Z X Y
      r D.M D.L ρ c0 hM hL hρ hc0 hr hX hY hYM hYdiff hg hz hneg hAB hF hcount hcross
    exact ⟨P,hp,hcov⟩
  obtain ⟨C,hcard,hcov⟩ := v141_slab_cover P1 P2 U V Z slab K
    (fun x hx => hC1 ((v201_slab_mem D.zeta a b c B1 B2 B3 B W x).mp hx).1)
    (fun x hx => hC2 ((v201_slab_mem D.zeta a b c B1 B2 B3 B W x).mp hx).2.1)
    (fun p _ q _ => hloc p q)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C,?_,hcov⟩
  calc
    _ ≤ _ := hcard
    _ ≤ (r^2*D.M)*(r^2*D.M)*K :=
      mul_le_mul_of_nonneg_right (mul_le_mul hP1 hP2 (by positivity) (by positivity)) hK
    _ = _ := by dsimp [K]; ring

end OpenAI086
