import OpenAI086.Section09_SparseCounting.TranslatedOutputs

/-! V201: connect the actual three-role slab, the actual indexed
translator/last-tuple outputs, and the finite box-count theorem. This
closes the local counting interface, subject to the explicit uniform
width/gap and earlier growth estimates. -/
namespace OpenAI086

noncomputable def v201Output (i j k : V116Role) (a f : V116Tuple) : V140Triple :=
  (a i+f i,a j+f j,a k+f k)

theorem v201_two_sum_mem (B : Finset ℝ) (a b : ℝ) (ha : a ∈ B) (hb : b ∈ B) :
    a+b ∈ v120IterSum B 2 := by
  change a+b ∈ v120Sumset B (v120Sumset B {0})
  apply (v120_mem_sumset _ _ _).mpr
  refine ⟨a,ha,b,?_,rfl⟩
  exact (v120_mem_sumset _ _ _).mpr ⟨b,hb,0,Finset.mem_singleton_self 0,by simp⟩

theorem v201_projected_form (i j k l : V116Role) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (x : V116Tuple) :
    v129Form ({i,j,k}:Finset V116Role) l x =
      ((i.val:ℝ)-(l.val:ℝ))*x i+((j.val:ℝ)-(l.val:ℝ))*x j+((k.val:ℝ)-(l.val:ℝ))*x k := by
  classical
  simp [v129Form,hij,hik,hjk] <;> ring

/-- The actual translated pair is in the slab: the two annular witnesses
add, so both the horizontal reserve and the upper radius are doubled. -/
theorem v201_output_mem_slab {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (H : V116SparseHypotheses D Cres gap) (i j k l : V116Role)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hT : ({i,j,k}:Finset V116Role) ⊆ D.core) (hl : l ∉ ({i,j,k}:Finset V116Role))
    (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (a f : V116Tuple) (ha : a ∈ D.tuples s) (hf : f ∈ D.tuples t)
    (B1 B2 B3 : Finset ℝ) (hai : a i ∈ B1) (haj : a j ∈ B2) (hak : a k ∈ B3)
    (hfi : f i ∈ B1) (hfj : f j ∈ B2) (hfk : f k ∈ B3)
    (R : ℝ) (hr1 : D.radius s ≤ R) (hr2 : D.radius t ≤ R) :
    v201Output i j k a f ∈ v201Slab D.zeta
      ((i.val:ℤ)-(l.val:ℤ)) ((j.val:ℤ)-(l.val:ℤ)) ((k.val:ℤ)-(l.val:ℤ))
      B1 B2 B3 (2*D.B) (2*D.ν*R) := by
  classical
  let T : Finset V116Role := {i,j,k}
  have hcard : T.card=3 := by simp [T,hij,hik,hjk]
  obtain ⟨n,hn,hlo,hhi⟩ := H.annular s hs a ha T hT hcard l hl
  obtain ⟨m,hm,hlo',hhi'⟩ := H.annular t ht f hf T hT hcard l hl
  let p : Fin d → ℤ := fun q => n q+m q
  have hp : v116ShiftBound p (2*D.B) := by
    intro q
    change |((n q+m q:ℤ):ℝ)| ≤ 2*D.B
    push_cast
    linarith only [abs_add_le (n q:ℝ) (m q:ℝ),hn q,hm q]
  have hp' : v116Shift p D.zeta = v116Shift n D.zeta+v116Shift m D.zeta := by
    simp only [p,v116Shift,Int.cast_add,add_mul,Finset.sum_add_distrib]
  have hs' : 0 < D.radius s := by unfold V116ProgressionData.radius; have hz := H.radius_pos; positivity
  have ht' : 0 < D.radius t := by unfold V116ProgressionData.radius; have hz := H.radius_pos; positivity
  have haform := v201_projected_form i j k l hij hik hjk a
  have hfform := v201_projected_form i j k l hij hik hjk f
  change v129Form T l a = _ at haform
  change v129Form T l f = _ at hfform
  change |v129Form T l a+36*v116Shift n D.zeta| ≤ D.ν*D.radius s at hhi
  change |v129Form T l f+36*v116Shift m D.zeta| ≤ D.ν*D.radius t at hhi'
  apply (v201_slab_mem _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨v201_two_sum_mem B1 _ _ hai hfi,v201_two_sum_mem B2 _ _ haj hfj,
    v201_two_sum_mem B3 _ _ hak hfk,p,hp,?_⟩
  dsimp [v201Output]
  push_cast
  rw [hp']
  rw [haform] at hhi
  rw [hfform] at hhi'
  have hb := abs_le.mp hhi
  have hb' := abs_le.mp hhi'
  have hν : 0 ≤ D.ν := by linarith [H.nu_ge]
  apply abs_le.mpr
  constructor
  · nlinarith only [hb.1,hb'.1,mul_le_mul_of_nonneg_left hr1 hν,mul_le_mul_of_nonneg_left hr2 hν]
  · nlinarith only [hb.2,hb'.2,mul_le_mul_of_nonneg_left hr1 hν,mul_le_mul_of_nonneg_left hr2 hν]

/-- Turn an actual triple box into the role-indexed center used by the
collision lemma. The unused role is immaterial. -/
noncomputable def v201RoleCenter (i j k : V116Role) (p : V140Triple) : V116Tuple :=
  fun r => if r=i then p.1 else if r=j then p.2.1 else if r=k then p.2.2 else 0

def v201Fits {d : ℕ} (D : V116ProgressionData d) (i j k : V116Role)
    (h : ℝ) (N K H : V116Role → ℤ) (x p : V140Triple) : Prop :=
  x.1-p.1 ∈ v127PaperU D.zeta h (N i) (K i) (H i) ∧
  x.2.1-p.2.1 ∈ v127PaperU D.zeta h (N j) (K j) (H j) ∧
  x.2.2-p.2.2 ∈ v127PaperU D.zeta h (N k) (K k) (H k)

theorem v201_fits_roles {d : ℕ} (D : V116ProgressionData d) (i j k : V116Role)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h : ℝ) (N K H : V116Role → ℤ)
    (a f : V116Tuple) (p : V140Triple) (hf : v201Fits D i j k h N K H (v201Output i j k a f) p) :
    ∀ r ∈ ({i,j,k}:Finset V116Role), a r+f r-v201RoleCenter i j k p r ∈
      v127PaperU D.zeta h (N r) (K r) (H r) := by
  intro r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · simpa [v201RoleCenter,v201Output,v201Fits] using hf.1
  · simpa [v201RoleCenter,v201Output,v201Fits,Ne.symm hij] using hf.2.1
  · simpa [v201RoleCenter,v201Output,v201Fits,Ne.symm hik,Ne.symm hjk] using hf.2.2

/-- The local counting step of p.87, now with actual translator scales
and actual last-range tuples. Its only geometry hypotheses are explicit
width/gap inequalities and the already constructed slab cover. -/
theorem v201_indexed_output_count {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres 50) (i j k l : V116Role)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hT : ({i,j,k}:Finset V116Role) ⊆ D.core) (hl : l ∉ ({i,j,k}:Finset V116Role))
    (S : Finset ℤ) (F : Finset V116Tuple) (a : ℤ → V116Tuple) (scale : V116Tuple → ℤ)
    (hS : S ⊆ D.scales) (ha : ∀ s ∈ S, a s ∈ D.tuples s)
    (hfs : ∀ f ∈ F, scale f ∈ D.scales) (hf : ∀ f ∈ F, f ∈ D.tuples (scale f))
    (h : ℝ) (N K J : V116Role → ℤ) (Γ A E : ℝ)
    (hh : 0 ≤ h) (hΓ : 0 < Γ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hΓlarge : 30*D.ν ≤ D.μ*Γ)
    (hn : ∀ r ∈ ({i,j,k}:Finset V116Role), (((J r+J r)*N r:ℤ):ℝ) ≤ A)
    (hk : ∀ r ∈ ({i,j,k}:Finset V116Role), h*(((J r+J r)*K r:ℤ):ℝ) ≤ E)
    (hQ1 : 6*A ≤ D.Q) (hQ2 : 54*A+144*D.B ≤ D.Q)
    (hSig : ∀ f ∈ F, ∀ g ∈ F, E ≤ D.Sig*max (D.radius (scale f)) (D.radius (scale g)))
    (hscalar : ∀ s ∈ S, 9*E ≤ D.μ*D.radius s/10)
    (hgap : ∀ s ∈ S, ∀ t ∈ S, t < s → Γ*D.radius t ≤ D.radius s)
    (hsmall : ∀ s ∈ S, ∀ f ∈ F, Γ*D.radius (scale f) ≤ D.radius s)
    (C : Finset V140Triple)
    (hcover : ∀ s ∈ S, ∀ f ∈ F, ∃ p ∈ C,
      v201Fits D i j k h N K J (v201Output i j k (a s) f) p) :
    S.card*F.card ≤ C.card := by
  classical
  let T : Finset V116Role := {i,j,k}
  have hcard : T.card=3 := by simp [T,hij,hik,hjk]
  have hi : i ∈ T := by simp [T]
  have hj : j ∈ T := by simp [T]
  have hneq (s : ℤ) (hs : s ∈ S) (t : ℤ) (ht : t ∈ S) (hst : t < s)
      (f : V116Tuple) (hfm : f ∈ F) (g : V116Tuple) (hgm : g ∈ F) (p : V140Triple)
      (hp : v201Fits D i j k h N K J (v201Output i j k (a s) f) p)
      (hq : v201Fits D i j k h N K J (v201Output i j k (a t) g) p) : False := by
    exact v201_different_same_box D Cres H T l hcard hT hl s t (scale f) (scale g)
      (hS hs) (hS ht) (hfs f hfm) (hfs g hgm) (a s) (a t) f g (ha s hs) (ha t ht) (hf f hfm) (hf g hgm)
      Γ A E h hΓ hA hE hh hΓlarge (hgap s hs t ht hst) (hsmall s hs f hfm) (hsmall s hs g hgm)
      N K J (v201RoleCenter i j k p) hn hk
      (v201_fits_roles D i j k hij hik hjk h N K J (a s) f p hp)
      (v201_fits_roles D i j k hij hik hjk h N K J (a t) g p hq) hQ2 (hscalar s hs)
  apply v142_count_from_cover S F C (fun s f => v201Output i j k (a s) f)
    (v201Fits D i j k h N K J) hcover
  intro s hs f hfm t ht g hgm p _ hp hq
  have hst : s=t := by
    rcases lt_trichotomy t s with hlt | heq | hgt
    · exact False.elim (hneq s hs t ht hlt f hfm g hgm p hp hq)
    · exact heq.symm
    · exact False.elim (hneq t ht s hs hgt g hgm f hfm p hq hp)
  subst t
  have hlabels (r : V116Role) (hr : r ∈ T) : f r=g r := by
    exact v201_same_translator_label D Cres 50 H (scale f) (scale g) (hfs f hfm) (hfs g hgm)
      f g (hf f hfm) (hf g hgm) r (hT hr) (a s r) (v201RoleCenter i j k p r) h hh
      (N r) (K r) (J r) A E (hn r hr) (hk r hr) hQ1 (hSig f hfm g hgm)
      (v201_fits_roles D i j k hij hik hjk h N K J (a s) f p hp r hr)
      (v201_fits_roles D i j k hij hik hjk h N K J (a s) g p hq r hr)
  exact ⟨rfl,H.pair_unique i (hT hi) j (hT hj) hij (scale f) (hfs f hfm) (scale g) (hfs g hgm)
    f (hf f hfm) g (hf g hgm) (hlabels i hi) (hlabels j hj)⟩

end OpenAI086
