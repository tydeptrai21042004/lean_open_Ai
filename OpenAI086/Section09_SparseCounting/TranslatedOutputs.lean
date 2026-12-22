import OpenAI086.Section09_SparseCounting.ActualSlab

/-! V201: derive the no-two-output property of the actual grid boxes.
The remaining upstream scale gaps and uniform reserve sizes are explicit
inequalities, not a supplied injective box assignment. -/
namespace OpenAI086

/-- Convert two memberships in the same actual grid box to a bounded
horizontal and scalar difference. -/
theorem v201_box_difference {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ)
    (N K t : ℤ) (A E x y p : ℝ) (hh : 0 ≤ h)
    (hA : (((t+t)*N:ℤ):ℝ) ≤ A) (hE : h*(((t+t)*K:ℤ):ℝ) ≤ E)
    (hx : x-p ∈ v127PaperU ζ h N K t) (hy : y-p ∈ v127PaperU ζ h N K t) :
    ∃ n : Fin d → ℤ, ∃ u : ℝ, v116ShiftBound n A ∧ |u| ≤ E ∧
      x-y = 6*v116Shift n ζ+u := by
  have hd := v200_neighborhood_sub ζ h N K t (x-p) (y-p) hx hy
  rw [show (x-p)-(y-p)=x-y by ring] at hd
  exact v201_neighborhood_witness ζ h N K (t+t) A E (x-y) hh hA hE hd

/-- Equal translators cannot place two different actual core labels in
one coordinate box. The combined finite neighborhood is the only source
of the shift and scalar error. -/
theorem v201_same_translator_label {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (H : V116SparseHypotheses D Cres gap) (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (f g : V116Tuple) (hf : f ∈ D.tuples s) (hg : g ∈ D.tuples t)
    (i : V116Role) (hi : i ∈ D.core) (a p h : ℝ) (hh : 0 ≤ h)
    (N K j : ℤ) (A E : ℝ)
    (hA : (((j+j)*N:ℤ):ℝ) ≤ A) (hE : h*(((j+j)*K:ℤ):ℝ) ≤ E)
    (hQ : 6*A ≤ D.Q) (hSig : E ≤ D.Sig*max (D.radius s) (D.radius t))
    (h1 : a+f i-p ∈ v127PaperU D.zeta h N K j)
    (h2 : a+g i-p ∈ v127PaperU D.zeta h N K j) : f i = g i := by
  by_contra hne
  obtain ⟨n,u,hn,hu,he⟩ := v201_box_difference D.zeta h N K j A E (a+f i) (a+g i) p hh hA hE h1 h2
  let m : Fin d → ℤ := fun k => -6*n k
  have hm : v116ShiftBound m D.Q := by
    intro k
    calc
      |(m k:ℝ)| = 6*|(n k:ℝ)| := by simp [m,abs_mul]
      _ ≤ 6*A := mul_le_mul_of_nonneg_left (hn k) (by norm_num)
      _ ≤ D.Q := hQ
  have hshift : v116Shift m D.zeta = -6*v116Shift n D.zeta := by
    unfold v116Shift m
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hs' := H.separated i hi s hs t ht f hf g hg hne m hm
  rw [show f i-g i+v116Shift m D.zeta=u by rw [hshift]; linarith only [he]] at hs'
  exact (not_lt_of_ge (hu.trans hSig)) hs'

/-- Absolute value of each progression coefficient, independent of the
role choices. -/
theorem v201_role_coeff_bound (i l : V116Role) : |(i.val:ℝ)-(l.val:ℝ)| ≤ 3 := by
  have hi : (i.val:ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
  have hl : (l.val:ℝ) ≤ 3 := by exact_mod_cast (show l.val ≤ 3 by omega)
  have hi0 : 0 ≤ (i.val:ℝ) := by positivity
  have hl0 : 0 ≤ (l.val:ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A box difference across three roles has scalar residual at most
9E. This avoids treating the combined scalar reserve as an independent
geometric assumption. -/
theorem v201_form_bound (T : Finset V116Role) (l : V116Role) (u : V116Tuple)
    (hT : T.card = 3) (E : ℝ) (hE : 0 ≤ E)
    (hu : ∀ i ∈ T, |u i| ≤ E) : |v129Form T l u| ≤ 9*E := by
  unfold v129Form
  calc
    _ ≤ ∑ i ∈ T, |((i.val:ℝ)-(l.val:ℝ))*u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ T, 3*E := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (v201_role_coeff_bound i l) (hu i hi) (abs_nonneg _) (by norm_num)
    _ = _ := by simp [hT] <;> ring

/-- Horizontal reserve of the same three-role form, including the four
annular witnesses. No magnitude bound on zeta is used. -/
theorem v201_box_shift_bound {d : ℕ} (T : Finset V116Role) (l : V116Role)
    (hT : T.card = 3) (n : V116Role → Fin d → ℤ) (m : Fin d → ℤ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hn : ∀ i ∈ T, v116ShiftBound (n i) A) (hm : v116ShiftBound m (4*B)) :
    v116ShiftBound (fun j => 6*(∑ i ∈ T, ((i.val:ℤ)-(l.val:ℤ))*n i j)+36*m j)
      (54*A+144*B) := by
  intro j
  push_cast
  have hform := v201_form_bound T l (fun i => (n i j:ℝ)) hT A hA (fun i hi => hn i hi j)
  unfold v129Form at hform
  calc
    _ ≤ |6*(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ))|+|36*(m j:ℝ)| := abs_add_le _ _
    _ = 6*|∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ)|+36*|(m j:ℝ)| := by
      rw [abs_mul,abs_mul]; norm_num
    _ ≤ 54*A+144*B := by
      linarith only [hform,hm j]

/-- Different translators are excluded by the actual pure-shift gap on
the rounded data (factor 50). Derive the linear-form reserves from the
coordinate witnesses; this works for every choice of three core roles. -/
theorem v201_different_translators {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres 50) (T : Finset V116Role) (l : V116Role)
    (hT : T.card = 3) (hsub : T ⊆ D.core) (hl : l ∉ T)
    (s t v w : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales) (hv : v ∈ D.scales) (hw : w ∈ D.scales)
    (a b f g : V116Tuple) (ha : a ∈ D.tuples s) (hb : b ∈ D.tuples t)
    (hf : f ∈ D.tuples v) (hg : g ∈ D.tuples w)
    (Γ A E : ℝ) (hΓ : 0 < Γ) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hΓlarge : 30*D.ν ≤ D.μ*Γ)
    (htgap : Γ*D.radius t ≤ D.radius s) (hvgap : Γ*D.radius v ≤ D.radius s)
    (hwgap : Γ*D.radius w ≤ D.radius s)
    (n : V116Role → Fin d → ℤ) (u : V116Tuple)
    (hx : ∀ i ∈ T, a i-b i+f i-g i=6*v116Shift (n i) D.zeta+u i)
    (hn : ∀ i ∈ T, v116ShiftBound (n i) A) (hu : ∀ i ∈ T, |u i| ≤ E)
    (hQ : 54*A+144*D.B ≤ D.Q) (hscalar : 9*E ≤ D.μ*D.radius s/10) : False := by
  obtain ⟨n1,hn1,hlo1,hhi1⟩ := H.annular s hs a ha T hsub hT l hl
  obtain ⟨n2,hn2,hlo2,hhi2⟩ := H.annular t ht b hb T hsub hT l hl
  obtain ⟨n3,hn3,hlo3,hhi3⟩ := H.annular v hv f hf T hsub hT l hl
  obtain ⟨n4,hn4,hlo4,hhi4⟩ := H.annular w hw g hg T hsub hT l hl
  have hr (k : ℤ) : 0 < D.radius k := by unfold V116ProgressionData.radius; have hp := H.radius_pos; positivity
  have hν : 0 ≤ D.ν := by linarith [H.nu_ge]
  have hB : 0 ≤ D.B := by linarith [H.B_ge]
  have hb' : |v129Residual D T l b n2| ≤ D.ν*D.radius t := hhi2
  have hf' : |v129Residual D T l f n3| ≤ D.ν*D.radius v := hhi3
  have hg' : |v129Residual D T l g n4| ≤ D.ν*D.radius w := hhi4
  have hsmall := v149_small_residuals D.μ D.ν (D.radius s) (D.radius t) (D.radius v) (D.radius w) Γ
    (v129Residual D T l b n2) (v129Residual D T l f n3) (v129Residual D T l g n4)
    H.mu_pos hν (hr s) hΓ hΓlarge htgap hvgap hwgap hb' hf' hg'
  let m : Fin d → ℤ := fun j => n1 j-n2 j+n3 j-n4 j
  let z : V116Tuple := fun i => a i-b i+f i-g i
  have hres := v203_abs_annular_difference (v129Residual D T l a n1) (v129Residual D T l b n2)
    (v129Residual D T l f n3) (v129Residual D T l g n4) D.μ D.ν (D.radius s)
    H.mu_pos (H.mu_le.trans H.nu_ge) (hr s) hlo1 hhi1 hsmall
  have hres' : 9*D.μ*D.radius s/10 ≤ |v129Residual D T l z m| ∧
      |v129Residual D T l z m| ≤ 2*D.ν*D.radius s := by
    dsimp [z,m]
    rw [v129_residual_difference]
    exact hres
  let p : Fin d → ℤ := fun j => 6*(∑ i ∈ T, ((i.val:ℤ)-(l.val:ℤ))*n i j)+36*m j
  have hp0 := v201_box_shift_bound T l hT n m A D.B hA hB hn
    (v117_four_shift_bound n1 n2 n3 n4 D.B hn1 hn2 hn3 hn4)
  have hp : v116ShiftBound p D.Q := fun j => (hp0 j).trans hQ
  have he := v129_box_linear_identity D T l z n u m hx
  exact v149_relaxed_gap_excludes D Cres H s hs ⟨a,ha⟩ p hp
    (v129Residual D T l z m) (v129Form T l u) hres'.1 hres'.2
    ((v201_form_bound T l u hT E hE hu).trans hscalar) he

/-- Extract every coordinate witness automatically from two outputs in
one actual grid box, then apply the different-translator exclusion. -/
theorem v201_different_same_box {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres 50) (T : Finset V116Role) (l : V116Role)
    (hT : T.card = 3) (hsub : T ⊆ D.core) (hl : l ∉ T)
    (s t v w : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales) (hv : v ∈ D.scales) (hw : w ∈ D.scales)
    (a b f g : V116Tuple) (ha : a ∈ D.tuples s) (hb : b ∈ D.tuples t)
    (hf : f ∈ D.tuples v) (hg : g ∈ D.tuples w)
    (Γ A E h : ℝ) (hΓ : 0 < Γ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hh : 0 ≤ h)
    (hΓlarge : 30*D.ν ≤ D.μ*Γ)
    (htgap : Γ*D.radius t ≤ D.radius s) (hvgap : Γ*D.radius v ≤ D.radius s)
    (hwgap : Γ*D.radius w ≤ D.radius s)
    (N K j : V116Role → ℤ) (p : V116Tuple)
    (hn : ∀ i ∈ T, (((j i+j i)*N i:ℤ):ℝ) ≤ A)
    (hk : ∀ i ∈ T, h*(((j i+j i)*K i:ℤ):ℝ) ≤ E)
    (h1 : ∀ i ∈ T, a i+f i-p i ∈ v127PaperU D.zeta h (N i) (K i) (j i))
    (h2 : ∀ i ∈ T, b i+g i-p i ∈ v127PaperU D.zeta h (N i) (K i) (j i))
    (hQ : 54*A+144*D.B ≤ D.Q) (hscalar : 9*E ≤ D.μ*D.radius s/10) : False := by
  classical
  have hx (i : V116Role) (hi : i ∈ T) : ∃ n : Fin d → ℤ, ∃ u : ℝ,
      v116ShiftBound n A ∧ |u| ≤ E ∧ a i-b i+f i-g i=6*v116Shift n D.zeta+u := by
    obtain ⟨n,u,hnb,hub,he⟩ := v201_box_difference D.zeta h (N i) (K i) (j i) A E
      (a i+f i) (b i+g i) (p i) hh (hn i hi) (hk i hi) (h1 i hi) (h2 i hi)
    exact ⟨n,u,hnb,hub,by linarith only [he]⟩
  let n : V116Role → Fin d → ℤ := fun i => if hi : i ∈ T then Classical.choose (hx i hi) else 0
  let u : V116Tuple := fun i => if hi : i ∈ T then Classical.choose (Classical.choose_spec (hx i hi)) else 0
  have hnu (i : V116Role) (hi : i ∈ T) : v116ShiftBound (n i) A ∧ |u i| ≤ E ∧
      a i-b i+f i-g i=6*v116Shift (n i) D.zeta+u i := by
    simpa [n,u,hi] using Classical.choose_spec (Classical.choose_spec (hx i hi))
  exact v201_different_translators D Cres H T l hT hsub hl s t v w hs ht hv hw a b f g ha hb hf hg
    Γ A E hΓ hA hE hΓlarge htgap hvgap hwgap n u (fun i hi => (hnu i hi).2.2)
    (fun i hi => (hnu i hi).1) (fun i hi => (hnu i hi).2.1) hQ hscalar

end OpenAI086
