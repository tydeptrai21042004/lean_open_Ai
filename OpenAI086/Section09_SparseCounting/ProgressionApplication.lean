import OpenAI086.Compat
import OpenAI086.Section09_SparseCounting.KeyGeometry
import OpenAI086.PaperProofs.PaperHeightScalarAssembly

/-! V209–V210: apply the sparse theorem to actual real-frequency tuple data.
The height-bin estimate is used on the fixed tuple, not on a discretized
frequency vector. The geometry, annular and side-window premises still
have to be derived from Sections 6–8 and equations (25), (31), (32).
All declarations in this module are source candidates, not kernel claims. -/
namespace OpenAI086

/-- Inputs before pair determination and multiplicity counting. The
original separation and annular tests are retained, with no pair premise. -/
structure V210FrequencyTests {d : ℕ} (D : V116ProgressionData d) : Prop where
  core_card : D.core.card = 3 ∨ D.core.card = 4
  radius_pos : 0 < D.R0
  mu_pos : 0 < D.μ
  mu_le : D.μ ≤ 1
  nu_ge : 1 ≤ D.ν
  B_ge : 1 ≤ D.B
  tuple_labels : ∀ s ∈ D.scales, ∀ a ∈ D.tuples s,
    (∀ i ∈ D.core, a i ∈ D.labels i) ∧ (∀ i ∉ D.core, a i = 0)
  separated : ∀ i ∈ D.core, ∀ s ∈ D.scales, ∀ t ∈ D.scales,
    ∀ a ∈ D.tuples s, ∀ b ∈ D.tuples t, a i ≠ b i →
      ∀ n : Fin d → ℤ, v116ShiftBound n D.Q →
        D.Sig * max (D.radius s) (D.radius t) < |a i-b i+v116Shift n D.zeta|
  annular : ∀ s ∈ D.scales, ∀ a ∈ D.tuples s,
    ∀ T : Finset V116Role, T ⊆ D.core → T.card = 3 → ∀ l : V116Role, l ∉ T →
      ∃ n : Fin d → ℤ, v116ShiftBound n D.B ∧
        D.μ * D.radius s ≤ |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i) + 36*v116Shift n D.zeta| ∧
        |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i) + 36*v116Shift n D.zeta| ≤ D.ν * D.radius s
  shift_margin : 72 * D.B ≤ D.Q
  separation_margin : 2 * D.ν ≤ D.Sig

theorem v210_radius_positive {d : ℕ} (D : V116ProgressionData d)
    (H : V210FrequencyTests D) (s : ℤ) : 0 < D.radius s := by
  unfold V116ProgressionData.radius
  exact mul_pos H.radius_pos (zpow_pos (by norm_num) _)

/-- The exclusion of one role gives a divisor of 36. No rational
approximation of the horizontal shifts is made. -/
theorem v210_shift_difference {d : ℕ} (ζ : Fin d → ℝ) (u v : Fin d → ℤ) (m : ℤ) :
    v116Shift (fun j => m*(u j-v j)) ζ = (m:ℝ)*(v116Shift u ζ-v116Shift v ζ) := by
  unfold v116Shift
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- Pair determination from the three-role annuli and hereditary
separation. Applies to both three-core and four-core tests, because
one can use the triple consisting of the fixed pair and any third role. -/
theorem v210_pair_unique {d : ℕ} (D : V116ProgressionData d)
    (H : V210FrequencyTests D) (i j : V116Role) (hi : i ∈ D.core)
    (hj : j ∈ D.core) (hij : i ≠ j) (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (a b : V116Tuple) (ha : a ∈ D.tuples s) (hb : b ∈ D.tuples t)
    (hai : a i = b i) (haj : a j = b j) : a = b := by
  classical
  funext k
  by_cases hk : k ∈ D.core
  · by_cases hki : k = i
    · simpa [hki] using hai
    by_cases hkj : k = j
    · simpa [hkj] using haj
    let T : Finset V116Role := {i,j,k}
    have hT : T ⊆ D.core := by
      intro x hx
      simp [T] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hTc : T.card = 3 := by simp [T,hij,Ne.symm hki,Ne.symm hkj]
    obtain ⟨l,hl⟩ : ∃ l : V116Role, l ∉ T := by
      by_contra! hn
      have he : T = Finset.univ := Finset.eq_univ_of_forall hn
      simp [he] at hTc
    have hkl : k ≠ l := by
      intro he
      apply hl
      simp [T, ← he]
    obtain ⟨u,hu,_,hu'⟩ := H.annular s hs a ha T hT hTc l hl
    obtain ⟨v,hv,_,hv'⟩ := H.annular t ht b hb T hT hTc l hl
    obtain ⟨m,hm,hm',hc⟩ := v117_role_divisor k l hkl
    let n : Fin d → ℤ := fun x => (6*m)*(u x-v x)
    have hn : v116ShiftBound n D.Q := by
      intro x
      have hmR : |(m:ℝ)| ≤ 6 := by exact_mod_cast hm
      have hdiff : |(u x:ℝ)-(v x:ℝ)| ≤ 2*D.B := by
        have h := v24_abs_sub_le (u x:ℝ) (v x:ℝ)
        linarith [hu x,hv x]
      have hm6 : |(6:ℝ)*(m:ℝ)| ≤ 36 := by
        rw [abs_mul]
        norm_num <;> linarith
      calc
        |(n x:ℝ)| = |(6:ℝ)*(m:ℝ)|*|(u x:ℝ)-(v x:ℝ)| := by simp [n,Int.cast_mul,Int.cast_sub,abs_mul,mul_assoc]
        _ ≤ 36*(2*D.B) := mul_le_mul hm6 hdiff (abs_nonneg _) (by norm_num)
        _ ≤ D.Q := by linarith [H.shift_margin]
    let c : ℝ := (k.val:ℝ)-(l.val:ℝ)
    let A : ℝ := (∑ x ∈ T, ((x.val:ℝ)-(l.val:ℝ))*a x)+36*v116Shift u D.zeta
    let B : ℝ := (∑ x ∈ T, ((x.val:ℝ)-(l.val:ℝ))*b x)+36*v116Shift v D.zeta
    have hshift := v210_shift_difference D.zeta u v (6*m)
    have hshift' : v116Shift n D.zeta = (6*(m:ℝ))*(v116Shift u D.zeta-v116Shift v D.zeta) := by simpa [n] using hshift
    have he : c*(a k-b k+v116Shift n D.zeta) = A-B := by
      dsimp [A,B,c]
      rw [hshift']
      have hiT : i ∉ ({j,k} : Finset V116Role) := by simp [hij,Ne.symm hki]
      have hjT : j ∉ ({k} : Finset V116Role) := by simp [Ne.symm hkj]
      simp only [T,Finset.sum_insert hiT,Finset.sum_insert hjT,Finset.sum_singleton,hai,haj]
      nlinarith only [congrArg (fun x : ℝ => x * (6*(v116Shift u D.zeta-v116Shift v D.zeta))) hm']
    have hnorm : |a k-b k+v116Shift n D.zeta| ≤ |A-B| := by
      rw [← he,abs_mul]
      have hh : 1 ≤ |c| := hc
      simpa using mul_le_mul_of_nonneg_right hh (abs_nonneg (a k-b k+v116Shift n D.zeta))
    have hAB : |A-B| ≤ 2*D.ν*max (D.radius s) (D.radius t) := by
      have hA : |A| ≤ D.ν*D.radius s := hu'
      have hB : |B| ≤ D.ν*D.radius t := hv'
      have hν : 0 ≤ D.ν := by linarith [H.nu_ge]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (D.radius s) (D.radius t)) hν
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (D.radius s) (D.radius t)) hν
      linarith [v24_abs_sub_le A B]
    by_contra hne
    have hsep := H.separated k hk s hs t ht a ha b hb hne n hn
    have hR : 0 ≤ max (D.radius s) (D.radius t) := (v210_radius_positive D H s).le.trans (le_max_left _ _)
    have hmargin := mul_le_mul_of_nonneg_right H.separation_margin hR
    exact (not_lt_of_ge ((hnorm.trans hAB).trans hmargin)) hsep
  · rw [(H.tuple_labels s hs a ha).2 k hk,(H.tuple_labels t ht b hb).2 k hk]

/-- One extra coordinate represents the fixed linear combination of the
three labels. The other coordinates are the unrestricted horizontal
frequencies, not approximations. -/
noncomputable def v210HeightVector {d : ℕ} (D : V116ProgressionData d)
    (T : Finset V116Role) (l : V116Role) (a : V116Tuple) : Fin (d+1) → ℝ :=
  Fin.cons (∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i) (fun j => 36*D.zeta j)

theorem v210_annular_height {d : ℕ} (D : V116ProgressionData d)
    (T : Finset V116Role) (l : V116Role) (a : V116Tuple)
    (n : Fin d → ℤ) (B : ℕ) (hB : 1 ≤ B) (hn : v116ShiftBound n (B:ℝ))
    (hpos : 0 < |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i)+36*v116Shift n D.zeta|) :
    v34HeightValue (d+1) B (v210HeightVector D T l a)
      |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i)+36*v116Shift n D.zeta| := by
  refine ⟨hpos,Fin.cons (1:ℤ) n,fun _ => 1,?_,fun _ => ⟨by omega,hB⟩,?_⟩
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa using (show (1:ℝ) ≤ (B:ℝ) by exact_mod_cast hB)
    · simpa using hn k
  · unfold v34Eval v210HeightVector v116Shift
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Int.cast_one,Nat.cast_one,div_one,one_mul]
    congr 1
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

noncomputable def v210HeightBudget (d B : ℕ) (μ ν : ℝ) : ℝ :=
  max 1 (((d+1:ℕ):ℝ)*(2*v34Width (d+1) B+(Real.log ν-Real.log μ)/Real.log 2+1))

/-- Multiplicity of a single fixed pair follows from Lemma 3.5; the
constant is logarithmic in the band width, not the number of depths. -/
theorem v210_pair_occurs {d : ℕ} (D : V116ProgressionData d)
    (H : V210FrequencyTests D) (B : ℕ) (hB : 1 ≤ B) (hDB : D.B ≤ B)
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (x y : ℝ) : ((v116PairOccurrences D i j x y).card:ℝ) ≤ v210HeightBudget d B D.μ D.ν := by
  classical
  let S := v116PairOccurrences D i j x y
  by_cases hS : S.Nonempty
  · obtain ⟨s,hs⟩ := hS
    have hs' := Finset.mem_filter.mp hs
    obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp (show (x,y) ∈ v116PairSet D i j s from hs'.2)
    have hc : ({i,j} : Finset V116Role).card < D.core.card := by
      have h2 : ({i,j} : Finset V116Role).card = 2 := by simp [hij]
      rcases H.core_card with h | h <;> omega
    obtain ⟨k,hk,hkn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hki : k ≠ i := by intro h; apply hkn; simp [h]
    have hkj : k ≠ j := by intro h; apply hkn; simp [h]
    let T : Finset V116Role := {i,j,k}
    have hT : T ⊆ D.core := by
      intro r hr
      simp [T] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    have hTc : T.card = 3 := by simp [T,hij,Ne.symm hki,Ne.symm hkj]
    obtain ⟨l,hl⟩ : ∃ l : V116Role, l ∉ T := by
      by_contra! hn
      have he : T = Finset.univ := Finset.eq_univ_of_forall hn
      simp [he] at hTc
    have hcount := v34_height_scale_count (d+1) B 1 (v210HeightVector D T l a)
      (1/D.R0) D.μ D.ν (by have hh := H.radius_pos; positivity) H.mu_pos
      (H.mu_le.trans H.nu_ge) (by omega) S (by
        intro t ht
        have ht' := Finset.mem_filter.mp ht
        obtain ⟨b,hb,heb⟩ := Finset.mem_image.mp (show (x,y) ∈ v116PairSet D i j t from ht'.2)
        have hab : a = b := v210_pair_unique D H i j hi hj hij s t hs'.1 ht'.1 a b ha hb
          ((congrArg Prod.fst hea).trans (congrArg Prod.fst heb).symm)
          ((congrArg Prod.snd hea).trans (congrArg Prod.snd heb).symm)
        subst b
        obtain ⟨n,hn,hlo,hhi⟩ := H.annular t ht'.1 a hb T hT hTc l hl
        let v := |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i)+36*v116Shift n D.zeta|
        have hv : 0 < v := (mul_pos H.mu_pos (v210_radius_positive D H t)).trans_le hlo
        refine ⟨v,v210_annular_height D T l a n B hB (fun j => (hn j).trans hDB) hv,?_⟩
        have hR : 0 < D.radius t := v210_radius_positive D H t
        have he : (1/D.R0*(2:ℝ)^(-t))^1*v = v/D.radius t := by
          rw [pow_one,zpow_neg,V116ProgressionData.radius]
          field_simp [H.radius_pos.ne', (zpow_pos (by norm_num : (0:ℝ)<2) t).ne'] <;> ring
        rw [he]
        exact ⟨(le_div_iff₀ hR).mpr hlo,(div_le_iff₀ hR).mpr hhi⟩)
    have hcount' : (S.card:ℝ) ≤ ((d+1:ℕ):ℝ)*(2*v34Width (d+1) B+(Real.log D.ν-Real.log D.μ)/Real.log 2+1) := by
      simpa only [Nat.cast_one,div_one] using hcount
    exact hcount'.trans (le_max_right _ _)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change (S.card:ℝ) ≤ _
    rw [he]
    simpa using (show (0:ℝ) ≤ v210HeightBudget d B D.μ D.ν from le_trans (by norm_num) (le_max_left _ _))

/-- Supply the two derived pair fields to the sparse-count theorem. The
remaining input hypotheses are exactly the label, side, gap and reserve
conditions; their analytic origin is not hidden in this theorem. -/
theorem v210_sparse_hypotheses {d : ℕ} (D : V116ProgressionData d) (H : V210FrequencyTests D)
    (Cres : ℝ) (B : ℕ) (hB : 1 ≤ B) (hDB : D.B ≤ B)
    (hL : v210HeightBudget d B D.μ D.ν ≤ D.L) (hM : 1 ≤ D.M)
    (hlabel : ∀ i ∈ D.core, ((D.labels i).card:ℝ) ≤ D.M)
    (hside0 : ∀ s ∈ D.scales, 0 ≤ D.sideBudget s)
    (hside : D.core.card = 3 → (∑ s ∈ D.scales, D.sideBudget s) ≤ D.M)
    (hinc : D.core.card = 3 → ∀ s ∈ D.scales, ∀ i ∈ D.core,
      ∀ a ∈ D.labels i, (v116LabelIncidence D i a s:ℝ) ≤ D.sideBudget s)
    (hgap : ∀ s ∈ D.scales, (D.tuples s).Nonempty → ∀ n : Fin d → ℤ, v116ShiftBound n D.Q →
      ¬ (D.μ * D.radius s / 1000 ≤ |v116Shift n D.zeta| ∧ |v116Shift n D.zeta| ≤ 1000*D.ν*D.radius s))
    (hQ : Cres*((d:ℝ)+1)^2*D.B ≤ D.Q) (hSig : Cres*((d:ℝ)+1)^2*D.ν ≤ D.Sig) :
    V116SparseHypotheses D Cres 1000 := by
  refine { core_card := H.core_card, radius_pos := H.radius_pos, M_ge := hM,
    L_ge := (le_max_left _ _).trans hL, B_ge := H.B_ge, mu_pos := H.mu_pos,
    mu_le := H.mu_le, nu_ge := H.nu_ge, label_bound := hlabel, tuple_labels := H.tuple_labels,
    pair_unique := ?_, pair_occurs := ?_, side_nonneg := hside0, side_sum := hside,
    side_incidence := hinc, separated := H.separated, annular := H.annular,
    pure_shift_gap := hgap, shift_reserve := hQ, separation_reserve := hSig }
  · intro i hi j hj hij s hs t ht a ha b hb
    exact v210_pair_unique D H i j hi hj hij s t hs ht a b ha hb
  · intro i hi j hj hij x y
    exact (v210_pair_occurs D H B hB hDB i j hi hj hij x y).trans hL

/-- Unequal role cardinalities in the first inequality of (34). -/
theorem v210_core_pair_mass {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres) (i j : V116Role) (hi : i ∈ D.core)
    (hj : j ∈ D.core) (hij : i ≠ j) :
    (∑ s ∈ D.scales, (D.count s:ℝ)) ≤ D.L*((D.labels i).card:ℝ)*((D.labels j).card:ℝ) := by
  classical
  have h := v125_restricted_pair_mass D Cres H D.scales (fun _ hs => hs) i j hi hj hij (D.labels i) (D.labels j)
  have he (s : ℤ) (hs : s ∈ D.scales) :
      (v124Restrict D (fun _ a => a i ∈ D.labels i ∧ a j ∈ D.labels j)).count s = D.count s := by
    unfold V116ProgressionData.count
    congr 1
    ext a
    rw [v124_restrict_mem]
    exact ⟨fun h => h.1,fun ha => ⟨ha,(H.tuple_labels s hs a ha).1 i hi,(H.tuple_labels s hs a ha).1 j hj⟩⟩
  have hsums : (∑ s ∈ D.scales, ((v124Restrict D (fun _ a => a i ∈ D.labels i ∧ a j ∈ D.labels j)).count s:ℝ)) = (∑ s ∈ D.scales, (D.count s:ℝ)) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [he s hs]
  rw [hsums] at h
  exact h

/-- The first inequality of (34) in the core/side case. The side size
is the sum of the actual scale energy budgets. -/
theorem v210_core_side_mass {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres) (hc : D.core.card=3) (i : V116Role) (hi : i ∈ D.core) :
    (∑ s ∈ D.scales, (D.count s:ℝ)) ≤ ((D.labels i).card:ℝ)*(∑ s ∈ D.scales, D.sideBudget s) := by
  classical
  have h := v135_core_side_mass D Cres H hc i hi D.scales (fun _ hs => hs) (D.labels i) (fun _ hx => hx)
  have he (s : ℤ) (hs : s ∈ D.scales) :
      (v124Restrict D (fun _ a => a i ∈ D.labels i)).count s = D.count s := by
    unfold V116ProgressionData.count
    congr 1
    ext a
    rw [v124_restrict_mem]
    exact ⟨fun h => h.1,fun ha => ⟨ha,(H.tuple_labels s hs a ha).1 i hi⟩⟩
  have hsums : (∑ s ∈ D.scales, ((v124Restrict D (fun _ a => a i ∈ D.labels i)).count s:ℝ)) = (∑ s ∈ D.scales, (D.count s:ℝ)) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [he s hs]
  rw [hsums] at h
  exact h

/-- Connect the V208 no-extra-premise candidate to the powered count.
No separate sparse mass assumption is passed to the application. -/
theorem v210_powered_count_candidate :
    ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ (d : ℕ) (D : V116ProgressionData d),
      V116SparseHypotheses D Cres →
      (∑ s ∈ D.scales, (D.count s:ℝ)^(1-1/4160:ℝ)) ≤
        (D.M^2)^(1-1/4160:ℝ) * ((C*v116SparseLog D*D.L^29)/
          ((1/2:ℝ)^(1-(1-1/4160):ℝ)*(1-(1/2:ℝ)^(1/2080:ℝ)/(1/2:ℝ)^(1-(1-1/4160):ℝ)))) := by
  obtain ⟨C,Cres,hC,hres,hmass⟩ := v208_sparse_mass_candidate
  exact ⟨C,Cres,hC,hres,fun d D H => v131_powered_from_sparse D Cres C H hC.le (hmass d D H)⟩

end OpenAI086
