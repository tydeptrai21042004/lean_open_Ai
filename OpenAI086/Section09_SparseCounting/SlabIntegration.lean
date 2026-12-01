import OpenAI086.Section09_SparseCounting.GrowthIntegration

/-! V140–V142: actual slab fibers and dependent finite box covers.
The quantitative collision margin of distinct anchors remains a premise
of the fiber construction, and the different-translator shift reserve
must still be obtained from the ordered scale ranges. -/
namespace OpenAI086

abbrev V140Triple := ℝ × ℝ × ℝ

/-- The local third-coordinate set is the projection of the actual
slab restricted to the first two coordinate boxes. -/
noncomputable def v140Fiber (S : Finset V140Triple) (U V : Finset ℝ)
    (a b : ℝ) : Finset ℝ := by
  classical
  exact (S.filter (fun x => x.1-a ∈ U ∧ x.2.1-b ∈ V)).image (fun x => x.2.2)

theorem v140_fiber_mem (S : Finset V140Triple) (U V : Finset ℝ) (a b z : ℝ) :
    z ∈ v140Fiber S U V a b ↔ ∃ x ∈ S, x.1-a ∈ U ∧ x.2.1-b ∈ V ∧ x.2.2=z := by
  classical
  simp only [v140Fiber,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,h1,h2⟩,he⟩; exact ⟨x,hx,h1,h2,he⟩
  · rintro ⟨x,hx,h1,h2,he⟩; exact ⟨x,⟨hx,h1,h2⟩,he⟩

/-- A maximal packing of a local fiber is covered by the same
neighborhood. Amplify that packing by all anchors, then use the
already derived global packing bound on the three-fold sumset. -/
theorem v140_fiber_cover (F A B U X Y : Finset ℝ) (r M L ρ c : ℝ)
    (hM : 0 < M) (hL : 0 < L) (hρ : 0 < ρ) (hc : 0 < c) (hr : 0 ≤ r)
    (hX : X.Nonempty) (hY : Y ⊆ X) (hYM : (X.card:ℝ) ≤ M*(Y.card:ℝ))
    (hYdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ U)
    (hg : ((v120Sumset X ((v120IterSum B 3).image Neg.neg)).card:ℝ) ≤ r^3*(X.card:ℝ))
    (hz : (0:ℝ) ∈ U) (hn : ∀ x ∈ U, -x ∈ U)
    (hA : A ⊆ B) (hF : F ⊆ v120IterSum B 2)
    (ha : c*ρ*M/L ≤ (A.card:ℝ))
    (hcross : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ p ∈ F, ∀ q ∈ F, a+p-(b+q) ∉ U) :
    ∃ P : Finset ℝ, P ⊆ F ∧ (P.card:ℝ) ≤ r^3*L/(c*ρ) ∧ F ⊆ v120Sumset P U := by
  classical
  obtain ⟨P,hP,hsep,hcov⟩ := v118_finite_packing F (fun p q => p-q ∈ U)
    (fun p => by simpa using hz)
    (fun p q hp => by rw [show q-p= -(p-q) by ring]; exact hn _ hp)
  let G := v120Sumset A P
  have hGsub : G ⊆ v120IterSum B 3 := by
    change v120Sumset A P ⊆ v120Sumset B (v120IterSum B 2)
    exact v120_sumset_mono hA (hP.trans hF)
  have hGsep : ∀ p ∈ G, ∀ q ∈ G, p ≠ q → p-q ∉ U := by
    intro p hp q hq hpq
    obtain ⟨a,ha,u,hu,rfl⟩ := (v120_mem_sumset A P p).mp hp
    obtain ⟨b,hb,v,hv,rfl⟩ := (v120_mem_sumset A P q).mp hq
    by_cases hab : a=b
    · subst b
      have huv : u≠v := by intro he; exact hpq (by rw [he])
      rw [show a+u-(a+v)=u-v by ring]
      exact hsep u hu v hv huv
    · exact hcross a ha b hb hab u (hP hu) v (hP hv)
  have hprod : A.card*P.card ≤ G.card := by
    apply v121_anchor_packing A P G (fun p q => p-q ∈ U) (fun p => by simpa using hz)
    · intro a ha p hp q hq hpq
      rw [show a+p-(a+q)=p-q by ring]
      exact hsep p hp q hq hpq
    · intro a ha b hb hab p hp q hq
      exact hcross a ha b hb hab p (hP hp) q (hP hq)
    · exact fun _ h => h
  have hgrowth := v128_growth_packing X Y B G U 3 r hY hGsub hGsep hYdiff hg
  have hYpos : 0 < (Y.card:ℝ) := by
    have hXp : 0 < (X.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
    by_contra! he
    have hh := mul_nonpos_of_nonneg_of_nonpos hM.le he
    linarith
  have hGc : (G.card:ℝ) ≤ r^3*M := by
    apply (mul_le_mul_right hYpos).mp
    calc
      _ ≤ _ := hgrowth
      _ ≤ r^3*(M*(Y.card:ℝ)) := mul_le_mul_of_nonneg_left hYM (pow_nonneg hr _)
      _ = _ := by ring
  refine ⟨P,hP,v128_local_third_bound A P G r L ρ M c hc hρ hL hM hr ha hGc hprod,?_⟩
  intro p hp
  obtain ⟨q,hq,hnear⟩ := hcov p hp
  exact (v120_mem_sumset _ _ _).mpr ⟨q,hq,p-q,hnear,by ring⟩

/-- Dependent slab centers: the third cover is local to each pair of
first and second boxes. The number of boxes is a sum of fiber sizes. -/
noncomputable def v141Centers (A B : Finset ℝ) (P : ℝ → ℝ → Finset ℝ) : Finset V140Triple := by
  classical
  exact (A.product B).biUnion (fun ab => (P ab.1 ab.2).image (fun z => (ab.1,ab.2,z)))

theorem v141_centers_count (A B : Finset ℝ) (P : ℝ → ℝ → Finset ℝ) (K : ℝ)
    (hP : ∀ a ∈ A, ∀ b ∈ B, ((P a b).card:ℝ) ≤ K) :
    ((v141Centers A B P).card:ℝ) ≤ (A.card:ℝ)*(B.card:ℝ)*K := by
  classical
  have hc : (v141Centers A B P).card ≤ ∑ ab ∈ A.product B,
      ((P ab.1 ab.2).image (fun z => (ab.1,ab.2,z))).card := by
    unfold v141Centers
    exact Finset.card_biUnion_le
  calc
    _ ≤ ∑ ab ∈ A.product B, (((P ab.1 ab.2).image (fun z => (ab.1,ab.2,z))).card:ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _ab ∈ A.product B, K := by
      apply Finset.sum_le_sum
      intro ab hab
      exact (show (((P ab.1 ab.2).image (fun z => (ab.1,ab.2,z))).card:ℝ) ≤ (P ab.1 ab.2).card by
        exact_mod_cast Finset.card_image_le).trans (hP ab.1 (Finset.mem_product.mp hab).1 ab.2 (Finset.mem_product.mp hab).2)
    _ = _ := by simp [Finset.card_product,Nat.cast_mul]

/-- Assemble the actual dependent finite cover and choose its centers
only after existence of local fiber covers has been proved. -/
theorem v141_slab_cover (A B U V W : Finset ℝ) (slab : Finset V140Triple)
    (K : ℝ) (h1 : ∀ x ∈ slab, x.1 ∈ v120Sumset A U)
    (h2 : ∀ x ∈ slab, x.2.1 ∈ v120Sumset B V)
    (hlocal : ∀ a ∈ A, ∀ b ∈ B, ∃ P : Finset ℝ, (P.card:ℝ) ≤ K ∧
      v140Fiber slab U V a b ⊆ v120Sumset P W) :
    ∃ C : Finset V140Triple, (C.card:ℝ) ≤ (A.card:ℝ)*(B.card:ℝ)*K ∧
      ∀ x ∈ slab, ∃ y ∈ C, x.1-y.1 ∈ U ∧ x.2.1-y.2.1 ∈ V ∧ x.2.2-y.2.2 ∈ W := by
  classical
  let P : ℝ → ℝ → Finset ℝ := fun a b => if ha : a ∈ A then
    if hb : b ∈ B then Classical.choose (hlocal a ha b hb) else ∅ else ∅
  have hspec : ∀ a ∈ A, ∀ b ∈ B, ((P a b).card:ℝ) ≤ K ∧
      v140Fiber slab U V a b ⊆ v120Sumset (P a b) W := by
    intro a ha b hb
    simpa [P,ha,hb] using Classical.choose_spec (hlocal a ha b hb)
  refine ⟨v141Centers A B P,v141_centers_count A B P K (fun a ha b hb => (hspec a ha b hb).1),?_⟩
  intro x hx
  obtain ⟨a,ha,u,hu,heu⟩ := (v120_mem_sumset _ _ _).mp (h1 x hx)
  obtain ⟨b,hb,v,hv,hev⟩ := (v120_mem_sumset _ _ _).mp (h2 x hx)
  have hxu : x.1-a ∈ U := by rw [show x.1-a=u by linarith]; exact hu
  have hxv : x.2.1-b ∈ V := by rw [show x.2.1-b=v by linarith]; exact hv
  have hxf : x.2.2 ∈ v140Fiber slab U V a b := (v140_fiber_mem slab U V a b x.2.2).mpr
    ⟨x,hx,hxu,hxv,rfl⟩
  obtain ⟨p,hp,w,hw,hew⟩ := (v120_mem_sumset _ _ _).mp ((hspec a ha b hb).2 hxf)
  refine ⟨(a,b,p),?_,hxu,hxv,?_⟩
  · unfold v141Centers
    exact Finset.mem_biUnion.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩
  · rw [show x.2.2-p=w by linarith]; exact hw

/-- A genuine box assignment follows from cover membership. A
no-two-output hypothesis is enough for counting, without assuming an
injective assignment as an extra object. -/
theorem v142_count_from_cover {A B C X : Type*} (T : Finset A) (F : Finset B)
    (boxes : Finset C) (output : A → B → X) (fits : X → C → Prop)
    (hcover : ∀ a ∈ T, ∀ b ∈ F, ∃ c ∈ boxes, fits (output a b) c)
    (hsep : ∀ a ∈ T, ∀ b ∈ F, ∀ a' ∈ T, ∀ b' ∈ F, ∀ c ∈ boxes,
      fits (output a b) c → fits (output a' b') c → a=a' ∧ b=b') :
    T.card*F.card ≤ boxes.card := by
  classical
  let S := T.product F
  let f : {p : A × B // p ∈ S} → C := fun p =>
    Classical.choose (hcover p.val.1 (Finset.mem_product.mp p.property).1
      p.val.2 (Finset.mem_product.mp p.property).2)
  have hs (p : {p : A × B // p ∈ S}) : f p ∈ boxes ∧ fits (output p.val.1 p.val.2) (f p) :=
    Classical.choose_spec (hcover p.val.1 (Finset.mem_product.mp p.property).1
      p.val.2 (Finset.mem_product.mp p.property).2)
  have hi : Function.Injective f := by
    intro p q he
    have hp := Finset.mem_product.mp p.property
    have hq := Finset.mem_product.mp q.property
    obtain ⟨ha,hb⟩ := hsep p.val.1 hp.1 p.val.2 hp.2 q.val.1 hq.1 q.val.2 hq.2
      (f p) (hs p).1 (hs p).2 (by rw [he]; exact (hs q).2)
    exact Subtype.ext (Prod.ext ha hb)
  have hc : ((Finset.univ : Finset {p : A × B // p ∈ S}).image f).card ≤ boxes.card :=
    Finset.card_le_card (by intro c hc; obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hc; exact (hs p).1)
  rw [Finset.card_image_iff.mpr (fun p _ q _ he => hi he),Finset.card_univ] at hc
  simpa [S,Finset.card_product] using hc

end OpenAI086
