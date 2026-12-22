import OpenAI086.Section09_SparseCounting.RangeIntegration

/-! V147: a common grid step and full relaxed hypothesis transport.
The original wide-gap theorem still uses gap = 1000. The grid theorem
uses gap = 50, with mu/2, 2*nu, Sigma/2 and Cres/4. This is an explicit
intermediate theorem, not a weakening of V116SparseMassGoal. -/
namespace OpenAI086

/-- A finite family of strictly positive reals has a positive common lower bound. -/
theorem v147_finite_lower {A : Type*} (S : Finset A) (f : A → ℝ)
    (hf : ∀ x ∈ S, 0 < f x) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, r ≤ f x := by
  classical
  revert hf
  induction S using Finset.induction_on with
  | empty => intro hf; exact ⟨1, by norm_num, by simp⟩
  | @insert a S ha ih =>
    intro hf
    obtain ⟨r,hr,hlo⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    refine ⟨min r (f a), lt_min hr (hf a (Finset.mem_insert_self _ _)), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hlo x hx)

structure V147GridBudget {d : ℕ} (D : V116ProgressionData d) (h : ℝ) : Prop where
  positive : 0 < h
  injective_margin : ∀ i ∈ D.core, ∀ a ∈ D.labels i, ∀ b ∈ D.labels i,
    a ≠ b → 12*h < |a-b|
  separation : ∀ s ∈ D.scales, (12+6*(d:ℝ)*D.Q)*h ≤ D.Sig*D.radius s/2
  annular : ∀ s ∈ D.scales, (54+216*(d:ℝ)*D.B)*h ≤ D.μ*D.radius s/2
  gap : ∀ s ∈ D.scales, 6*(d:ℝ)*D.Q*h ≤ D.μ*D.radius s/1000

/-- Choose a single positive step after the finite data, independent of
which occurrence or shift is subsequently tested. -/
theorem v147_grid_exists {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres) (hc : 0 < Cres) :
    ∃ h : ℝ, V147GridBudget D h := by
  classical
  let A := D.core.biUnion D.labels
  let f : ℝ × ℝ → ℝ := fun p => if p.1=p.2 then 1 else |p.1-p.2|
  obtain ⟨e,he,heA⟩ := v147_finite_lower (A.product A) f (by
    intro p hp
    dsimp [f]
    split_ifs with hh
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr hh))
  obtain ⟨r,hr,hrS⟩ := v147_finite_lower D.scales D.radius (by
    intro s hs
    unfold V116ProgressionData.radius
    have hp := H.radius_pos
    positivity)
  have hQ : 0 ≤ D.Q := le_trans (by have hb := H.B_ge; positivity) H.shift_reserve
  have hSig : 0 < D.Sig := lt_of_lt_of_le (by have hn := H.nu_ge; positivity) H.separation_reserve
  let K : ℝ := 1+12+6*(d:ℝ)*D.Q+54+216*(d:ℝ)*D.B
  have hK : 0 < K := by dsimp [K]; have hb := H.B_ge; positivity
  let m := min (D.Sig*r/2) (D.μ*r/1000)
  have hm : 0 < m := lt_min (by positivity) (by have hp := H.mu_pos; positivity)
  let h := min (e/24) (m/K)
  have hh : 0 < h := lt_min (by positivity) (div_pos hm hK)
  have heh : h ≤ e/24 := min_le_left _ _
  have hKh : K*h ≤ m := by
    have ht : h ≤ m/K := min_le_right _ _
    have := (le_div_iff₀ hK).mp ht
    simpa [mul_comm] using this
  have hdB : 0 ≤ (d:ℝ)*D.B := mul_nonneg (by positivity) (by linarith [H.B_ge])
  have h1 : (12+6*(d:ℝ)*D.Q) ≤ K := by dsimp [K]; nlinarith only [hdB]
  have h2 : (54+216*(d:ℝ)*D.B) ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg (show 0 ≤ (d:ℝ) by positivity) hQ]
  have h3 : 6*(d:ℝ)*D.Q ≤ K := by dsimp [K]; nlinarith only [hdB]
  refine ⟨h,hh,?_,?_,?_,?_⟩
  · intro i hi a ha b hb hab
    have hap : a ∈ A := Finset.mem_biUnion.mpr ⟨i,hi,ha⟩
    have hbp : b ∈ A := Finset.mem_biUnion.mpr ⟨i,hi,hb⟩
    have hbound := heA (a,b) (Finset.mem_product.mpr ⟨hap,hbp⟩)
    simp [f,hab] at hbound
    linarith
  · intro s hs
    calc
      _ ≤ K*h := mul_le_mul_of_nonneg_right h1 hh.le
      _ ≤ m := hKh
      _ ≤ D.Sig*r/2 := min_le_left _ _
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hrS s hs) hSig.le]
  · intro s hs
    have hmu := H.mu_pos
    calc
      _ ≤ K*h := mul_le_mul_of_nonneg_right h2 hh.le
      _ ≤ m := hKh
      _ ≤ D.μ*r/1000 := min_le_right _ _
      _ ≤ D.μ*D.radius s/1000 := by nlinarith [mul_le_mul_of_nonneg_left (hrS s hs) hmu.le]
      _ ≤ _ := by nlinarith [mul_pos hmu (hr.trans_le (hrS s hs))]
  · intro s hs
    calc
      _ ≤ K*h := mul_le_mul_of_nonneg_right h3 hh.le
      _ ≤ m := hKh
      _ ≤ D.μ*r/1000 := min_le_right _ _
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hrS s hs) H.mu_pos.le]

/-- Transport all three coefficients of an actual annular witness. -/
theorem v147_annular_error {d : ℕ} (D : V116ProgressionData d) (h : ℝ) (hh : 0 < h)
    (a : V116Tuple) (T : Finset V116Role) (hc : T.card=3) (l : V116Role)
    (n : Fin d → ℤ) (hB : 0 ≤ D.B) (hn : v116ShiftBound n D.B) :
    |((∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*v123Round h (a i)) +
      36*v116Shift n (fun j => v123Round h (D.zeta j))) -
      ((∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i)+36*v116Shift n D.zeta)| ≤
      (54+216*(d:ℝ)*D.B)*h := by
  have hshift := v123_shift_error n D.zeta (fun j => v123Round h (D.zeta j)) D.B (6*h)
    hB (by positivity) hn (fun j => v123_round_error h (D.zeta j) hh)
  have hsum : |∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(v123Round h (a i)-a i)| ≤ 54*h := by
    calc
      _ ≤ ∑ i ∈ T, |((i.val:ℝ)-(l.val:ℝ))*(v123Round h (a i)-a i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ T, 3*(6*h) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        apply mul_le_mul _ (v123_round_error h (a i) hh) (abs_nonneg _) (by norm_num)
        have hi3 : (i.val:ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
        have hl3 : (l.val:ℝ) ≤ 3 := by exact_mod_cast (show l.val ≤ 3 by omega)
        exact abs_le.mpr ⟨by have : 0 ≤ (i.val:ℝ) := by positivity; linarith,
          by have : 0 ≤ (l.val:ℝ) := by positivity; linarith⟩
      _ = _ := by simp [hc] <;> ring
  rw [show (∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*v123Round h (a i)) +
      36*v116Shift n (fun j => v123Round h (D.zeta j)) -
      ((∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i)+36*v116Shift n D.zeta) =
      (∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(v123Round h (a i)-a i)) +
      36*(v116Shift n (fun j => v123Round h (D.zeta j))-v116Shift n D.zeta) by
        simp only [mul_sub,Finset.sum_sub_distrib]; ring]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 54*h+36*((d:ℝ)*D.B*(6*h)) := by rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (36:ℝ))]; linarith
    _ = _ := by ring

noncomputable def v147GridData {d : ℕ} (D : V116ProgressionData d) (h : ℝ) : V116ProgressionData d :=
  {v132RoundedData D h with μ := D.μ/2, ν := 2*D.ν, Sig := D.Sig/2}

/-- Every rounded pair occurrence comes from the corresponding original pair. -/
theorem v147_pair_occurrences {d : ℕ} (D : V116ProgressionData d) (Cres h : ℝ)
    (H : V116SparseHypotheses D Cres) (G : V147GridBudget D h)
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core)
    (a b : ℝ) (ha : a ∈ D.labels i) (hb : b ∈ D.labels j) :
    v116PairOccurrences (v147GridData D h) i j (v123Round h a) (v123Round h b) ⊆
      v116PairOccurrences D i j a b := by
  classical
  intro s hs
  have hh := Finset.mem_filter.mp hs
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (show (v123Round h a,v123Round h b) ∈
    v116PairSet (v147GridData D h) i j s from hh.2)
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show t ∈ (D.tuples s).image (v132RoundedTuple h) from ht)
  have hlabels := (H.tuple_labels s hh.1 u hu).1
  have h1 := v132_round_injective (D.labels i) h G.positive (G.injective_margin i hi)
    (hlabels i hi) ha (congrArg Prod.fst he)
  have h2 := v132_round_injective (D.labels j) h G.positive (G.injective_margin j hj)
    (hlabels j hj) hb (congrArg Prod.snd he)
  exact Finset.mem_filter.mpr ⟨hh.1,Finset.mem_image.mpr ⟨u,hu,Prod.ext h1 h2⟩⟩

/-- Exact transport of incidence at a rounded label. -/
theorem v147_incidence {d : ℕ} (D : V116ProgressionData d) (Cres h : ℝ)
    (H : V116SparseHypotheses D Cres) (G : V147GridBudget D h)
    (i : V116Role) (hi : i ∈ D.core) (s : ℤ) (hs : s ∈ D.scales) (a : ℝ) (ha : a ∈ D.labels i) :
    v116LabelIncidence (v147GridData D h) i (v123Round h a) s = v116LabelIncidence D i a s := by
  classical
  have hinj := fun j hj => v132_round_injective (D.labels j) h G.positive (G.injective_margin j hj)
  have he : ((v147GridData D h).tuples s).filter (fun t => t i=v123Round h a) =
      ((D.tuples s).filter (fun t => t i=a)).image (v132RoundedTuple h) := by
    ext t
    constructor
    · intro ht
      obtain ⟨ht,hc⟩ := Finset.mem_filter.mp ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show t ∈ (D.tuples s).image (v132RoundedTuple h) from ht)
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hinj i hi ((H.tuple_labels s hs u hu).1 i hi) ha hc⟩,rfl⟩
    · intro ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hu,hc⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,by simp [v132RoundedTuple,hc]⟩
  unfold v116LabelIncidence
  rw [he]
  exact Finset.card_image_iff.mpr (fun u hu v hv he =>
    v132_tuple_injective D Cres h H hinj s s hs hs u v (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 he)

/-- A nonempty rounded pair-occurrence set supplies both original labels. -/
theorem v147_pair_labels {d : ℕ} (D : V116ProgressionData d) (Cres h : ℝ)
    (H : V116SparseHypotheses D Cres) (i j : V116Role) (hi : i ∈ D.core)
    (hj : j ∈ D.core) (a b : ℝ)
    (s : ℤ) (hs : s ∈ v116PairOccurrences (v147GridData D h) i j a b) :
    a ∈ (D.labels i).image (v123Round h) ∧ b ∈ (D.labels j).image (v123Round h) := by
  classical
  have hh := Finset.mem_filter.mp hs
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (show (a,b) ∈
    v116PairSet (v147GridData D h) i j s from hh.2)
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show t ∈ (D.tuples s).image (v132RoundedTuple h) from ht)
  have hlabels := (H.tuple_labels s hh.1 u hu).1
  exact ⟨Finset.mem_image.mpr ⟨u i,hlabels i hi,congrArg Prod.fst he⟩,
    Finset.mem_image.mpr ⟨u j,hlabels j hj,congrArg Prod.snd he⟩⟩

/-- The rounded data satisfy the complete relaxed record, with the original
occurrence budgets and shift reserve. The weaker gap is explicit in the type. -/
theorem v147_grid_hypotheses {d : ℕ} (D : V116ProgressionData d) (Cres h : ℝ)
    (H : V116SparseHypotheses D Cres) (hc : 0 < Cres) (G : V147GridBudget D h) :
    V116SparseHypotheses (v147GridData D h) (Cres/4) 50 := by
  classical
  have hinj := fun j hj => v132_round_injective (D.labels j) h G.positive (G.injective_margin j hj)
  have hQ : 0 ≤ D.Q := le_trans (by have hb := H.B_ge; positivity) H.shift_reserve
  have hSig : 0 < D.Sig := lt_of_lt_of_le (by have hn := H.nu_ge; positivity) H.separation_reserve
  have hB : 0 ≤ D.B := by linarith [H.B_ge]
  have hμν := H.mu_le.trans H.nu_ge
  have hr (s : ℤ) : 0 < D.radius s := by
    unfold V116ProgressionData.radius
    have hp := H.radius_pos
    positivity
  refine { core_card := H.core_card, radius_pos := H.radius_pos, M_ge := H.M_ge,
    L_ge := H.L_ge, B_ge := H.B_ge, mu_pos := by change 0 < D.μ/2; linarith [H.mu_pos],
    mu_le := by change D.μ/2 ≤ 1; linarith [H.mu_le],
    nu_ge := by change 1 ≤ 2*D.ν; linarith [H.nu_ge],
    label_bound := ?_, tuple_labels := ?_, pair_unique := ?_, pair_occurs := ?_,
    side_nonneg := H.side_nonneg, side_sum := H.side_sum, side_incidence := ?_,
    separated := ?_, annular := ?_, pure_shift_gap := ?_, shift_reserve := ?_, separation_reserve := ?_ }
  · intro i hi
    change (((D.labels i).image (v123Round h)).card:ℝ) ≤ D.M
    exact (show (((D.labels i).image (v123Round h)).card:ℝ) ≤ (D.labels i).card by
      exact_mod_cast Finset.card_image_le).trans (H.label_bound i hi)
  · intro s hs t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (show t ∈ (D.tuples s).image (v132RoundedTuple h) from ht)
    have hlabels := H.tuple_labels s hs a ha
    refine ⟨fun i hi => Finset.mem_image.mpr ⟨a i,hlabels.1 i hi,rfl⟩,?_⟩
    intro i hi
    change v123Round h (a i) = 0
    rw [hlabels.2 i hi]
    simp [v123Round]
  · intro i hi j hj hij s hs t ht a ha b hb h1 h2
    exact v132_pair_unique_preserved D Cres h H hinj i j hi hj hij s t hs ht a b ha hb h1 h2
  · intro i hi j hj hij a b
    let S := v116PairOccurrences (v147GridData D h) i j a b
    by_cases hS : S.Nonempty
    · obtain ⟨s,hs⟩ := hS
      obtain ⟨ha,hb⟩ := v147_pair_labels D Cres h H i j hi hj a b s hs
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      have ht := Finset.card_le_card (v147_pair_occurrences D Cres h H G i j hi hj x y hx hy)
      exact (show ((v116PairOccurrences (v147GridData D h) i j (v123Round h x) (v123Round h y)).card:ℝ) ≤
        (v116PairOccurrences D i j x y).card by exact_mod_cast ht).trans (H.pair_occurs i hi j hj hij x y)
    · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      change (S.card:ℝ) ≤ D.L
      rw [he]
      simpa using (show 0 ≤ D.L by linarith [H.L_ge])
  · intro hc3 s hs i hi a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (show a ∈ (D.labels i).image (v123Round h) from ha)
    rw [v147_incidence D Cres h H G i hi s hs x hx]
    exact H.side_incidence hc3 s hs i hi x hx
  · intro i hi s hs t ht a ha b hb hab n hn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show a ∈ (D.tuples s).image (v132RoundedTuple h) from ha)
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (show b ∈ (D.tuples t).image (v132RoundedTuple h) from hb)
    have hne : u i ≠ v i := by intro he; apply hab; simp [v132RoundedTuple,he]
    have hsep := H.separated i hi s hs t ht u hu v hv hne n hn
    have hsh := v123_shift_error n D.zeta (fun j => v123Round h (D.zeta j)) D.Q (6*h)
      hQ (by have hh := G.positive; positivity) hn (fun j => v123_round_error h (D.zeta j) G.positive)
    have hR : 0 < max (D.radius s) (D.radius t) := (hr s).trans_le (le_max_left _ _)
    have hbud := G.separation s hs
    have hbud' : 2*(6*h)+(d:ℝ)*D.Q*(6*h) ≤ D.Sig*max (D.radius s) (D.radius t)/2 := by
      have hh := mul_le_mul_of_nonneg_left (le_max_left (D.radius s) (D.radius t)) hSig.le
      nlinarith only [hbud,hh]
    exact v123_separation_margin (u i) (v123Round h (u i)) (v116Shift n D.zeta)
      (v116Shift n (fun j => v123Round h (D.zeta j))) (v i) (v123Round h (v i)) D.Sig
      (max (D.radius s) (D.radius t)) (6*h) ((d:ℝ)*D.Q*(6*h)) hSig hR
      (v123_round_error h (u i) G.positive) (v123_round_error h (v i) G.positive) hsh hsep hbud'
  · intro s hs a ha T hT hcard l hl
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show a ∈ (D.tuples s).image (v132RoundedTuple h) from ha)
    obtain ⟨n,hn,hlo,hhi⟩ := H.annular s hs u hu T hT hcard l hl
    have he := (v147_annular_error D h G.positive u T hcard l n hB hn).trans (G.annular s hs)
    exact ⟨n,hn,v203_abs_annular_margin _ _ D.μ D.ν (D.radius s) H.mu_pos hμν (hr s) hlo hhi he⟩
  · intro s hs hocc n hn
    obtain ⟨a,ha⟩ := hocc
    obtain ⟨u,hu,_⟩ := Finset.mem_image.mp (show a ∈ (D.tuples s).image (v132RoundedTuple h) from ha)
    have hsh := v123_shift_error n D.zeta (fun j => v123Round h (D.zeta j)) D.Q (6*h)
      hQ (by have hh := G.positive; positivity) hn (fun j => v123_round_error h (D.zeta j) G.positive)
    have he : |v116Shift n (fun j => v123Round h (D.zeta j))-v116Shift n D.zeta| ≤ D.μ*D.radius s/1000 := by
      have hb := G.gap s hs
      nlinarith only [hsh,hb]
    have hh := v123_gap_margin _ _ D.μ D.ν (D.radius s) H.mu_pos hμν (hr s)
      (H.pure_shift_gap s hs ⟨u,hu⟩ n hn) he
    change ¬ (D.μ/2*D.radius s/50 ≤ |v116Shift n (fun j => v123Round h (D.zeta j))| ∧
      |v116Shift n (fun j => v123Round h (D.zeta j))| ≤ 50*(2*D.ν)*D.radius s)
    convert hh using 2 <;> ring
  · change Cres/4*((d:ℝ)+1)^2*D.B ≤ D.Q
    have ht := H.shift_reserve
    have hn : 0 ≤ Cres*((d:ℝ)+1)^2*D.B := by positivity
    nlinarith only [ht,hn]
  · change Cres/4*((d:ℝ)+1)^2*(2*D.ν) ≤ D.Sig/2
    nlinarith only [H.separation_reserve]

end OpenAI086
