import OpenAI086.Section09_SparseCounting.OrderedBlocks

/-! V203: build the four ranges for an actual restricted key, and thin
its occupied second range using an absolute logarithmic budget. -/
namespace OpenAI086

noncomputable def v203Occupied {d : ℕ} (D : V116ProgressionData d) (S : Finset ℤ) : Finset ℤ :=
  S.filter (fun s => 0 < D.count s)

noncomputable def v203ScaleMass {d : ℕ} (D : V116ProgressionData d) (S : Finset ℤ) : ℝ :=
  ∑ s ∈ S, (D.count s:ℝ)

theorem v203_occupied_mass {d : ℕ} (D : V116ProgressionData d) (S : Finset ℤ) :
    v203ScaleMass D (v203Occupied D S) = v203ScaleMass D S := by
  classical
  unfold v203ScaleMass v203Occupied
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs with h
  · rfl
  · have he : D.count s = 0 := by omega
    simp [he]

/-- Output four ordered finite sets. The mass and scale witnesses refer
to the actual tuple record, not a separate numerical list. -/
theorem v203_four_actual_ranges {d : ℕ} (D : V116ProgressionData d) (S : Finset ℤ)
    (δ ρ : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hM : 0 < D.M)
    (hcap : ∀ s ∈ S, (D.count s:ℝ) ≤ δ*D.M^2)
    (hmass : v203ScaleMass D S = ρ*D.M^2) (hlarge : 8*δ ≤ ρ) :
    ∃ A B C F : Finset ℤ,
      A ∪ B ∪ C ∪ F = v203Occupied D S ∧
      (∀ s ∈ A, ∀ t ∈ B ∪ C ∪ F, t < s) ∧
      (∀ s ∈ B, ∀ t ∈ C ∪ F, t < s) ∧
      (∀ s ∈ C, ∀ t ∈ F, t < s) ∧
      (∀ V ∈ [A,B,C,F], ρ*D.M^2/8 ≤ v203ScaleMass D V ∧ ρ/(8*δ) ≤ (V.card:ℝ)) := by
  classical
  let O := v203Occupied D S
  let xs := O.sort (· ≥ ·)
  let w : ℤ → ℝ := fun s => D.count s
  have hn : xs.Nodup := Finset.sort_nodup _ _
  have hsorted := v203_strict_of_sorted xs (Finset.pairwise_sort _ _) hn
  have hmass' : v126Mass w xs = ρ*D.M^2 := by
    rw [v203_mass_toFinset w xs hn]
    change (∑ s ∈ xs.toFinset, (D.count s:ℝ)) = _
    have hset : xs.toFinset = O := by simp [xs]
    rw [hset]
    change v203ScaleMass D O = _
    exact (v203_occupied_mass D S).trans hmass
  have hw : ∀ a ∈ xs, 0 ≤ w a ∧ w a ≤ δ*D.M^2 := by
    intro a ha
    have ho : a ∈ O := by simpa [xs] using ha
    exact ⟨by positivity,hcap a (Finset.mem_filter.mp ho).1⟩
  obtain ⟨a,b,c,f,he,ha,hb,hc,hf⟩ := v126_four_ranges w xs (δ*D.M^2)
    (by positivity) hw (by rw [hmass']; nlinarith only [mul_le_mul_of_nonneg_right hlarge (sq_nonneg D.M)])
  have hp : (a++(b++(c++f))).Pairwise (· > ·) := by
    rw [he] at hsorted
    simpa only [List.append_assoc] using hsorted
  have htail := v203_right_order a (b++(c++f)) hp
  have htail' := v203_right_order b (c++f) htail
  have hca := v203_cross_order a (b++(c++f)) hp
  have hcb := v203_cross_order b (c++f) htail
  have hcc := v203_cross_order c f htail'
  have na := v203_strict_nodup a (v203_left_order a _ hp)
  have nb := v203_strict_nodup b (v203_left_order b _ htail)
  have nc := v203_strict_nodup c (v203_left_order c _ htail')
  have nf := v203_strict_nodup f (v203_right_order c f htail')
  have hset : a.toFinset ∪ b.toFinset ∪ c.toFinset ∪ f.toFinset = O := by
    ext s
    have hh : s ∈ xs ↔ s ∈ O := by simp [xs]
    rw [he] at hh
    simpa [Finset.mem_union,List.mem_append] using hh
  have hm (u : List ℤ) (hu : u.Nodup) (hh : v126Mass w xs/8 ≤ v126Mass w u)
      (hsub : u.toFinset ⊆ O) : ρ*D.M^2/8 ≤ v203ScaleMass D u.toFinset ∧
        ρ/(8*δ) ≤ (u.toFinset.card:ℝ) := by
    rw [hmass',v203_mass_toFinset w u hu] at hh
    refine ⟨hh,v126_occupied_count w u.toFinset δ D.M ρ hδ hM ?_ hh⟩
    intro s hs
    exact hcap s (Finset.mem_filter.mp (hsub hs)).1
  have hsub (V : Finset ℤ) (hV : V ∈ [a.toFinset,b.toFinset,c.toFinset,f.toFinset]) : V ⊆ O := by
    intro s hs
    rw [← hset]
    simp only [List.mem_cons,List.mem_nil_iff,false_or] at hV
    rcases hV with rfl | rfl | rfl | rfl <;> simp [hs]
  refine ⟨a.toFinset,b.toFinset,c.toFinset,f.toFinset,hset,?_,?_,?_,?_⟩
  · intro s hs t ht
    exact hca s (by simpa using hs) t (by simpa [Finset.mem_union,List.mem_append,or_assoc] using ht)
  · intro s hs t ht
    exact hcb s (by simpa using hs) t (by simpa [Finset.mem_union,List.mem_append] using ht)
  · intro s hs t ht
    exact hcc s (by simpa using hs) t (by simpa using ht)
  · intro V hV
    have hVo := hsub V hV
    simp only [List.mem_cons,List.mem_nil_iff,false_or] at hV
    rcases hV with rfl | rfl | rfl | rfl
    · exact hm a na ha hVo
    · exact hm b nb hb hVo
    · exact hm c nc hc hVo
    · exact hm f nf hf hVo

/-- Instantiate the four-range construction for each actual future key.
All sizes use the restricted key record and agree with v200KeyMass. -/
theorem v203_key_ranges {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : V150Key J K) (δ ρ : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hM : 0 < D.M)
    (hcap : ∀ s ∈ S key.1, (D.count s:ℝ) ≤ δ*D.M^2)
    (hm : v200KeyMass D C S key = ρ*D.M^2) (hlarge : 8*δ ≤ ρ) :
    let E := v202KeyData D C S key
    ∃ A B G F : Finset ℤ,
      A ∪ B ∪ G ∪ F = v203Occupied E (S key.1) ∧
      (∀ s ∈ A, ∀ t ∈ B ∪ G ∪ F, t < s) ∧
      (∀ s ∈ B, ∀ t ∈ G ∪ F, t < s) ∧
      (∀ s ∈ G, ∀ t ∈ F, t < s) ∧
      (∀ V ∈ [A,B,G,F], ρ*D.M^2/8 ≤ v203ScaleMass E V ∧ ρ/(8*δ) ≤ (V.card:ℝ)) := by
  classical
  dsimp only
  apply v203_four_actual_ranges (v202KeyData D C S key) (S key.1) δ ρ hδ hρ hM _ _ hlarge
  · intro s hs
    have hc : (v202KeyData D C S key).count s ≤ D.count s := by
      apply Finset.card_le_card
      intro a ha
      exact ((v124_restrict_mem D _ s a).mp ha).1
    exact (show ((v202KeyData D C S key).count s:ℝ) ≤ D.count s by exact_mod_cast hc).trans (hcap s hs)
  · exact (v202_key_mass_eq D C S key).trans hm

/-- An explicit uniform logarithmic thinning budget, with the constants
from v202Gamma. The ceiling is taken in Nat, independent of all depths. -/
theorem v203_log_thinning {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (H : V116SparseHypotheses D Cres gap) :
    ∃ k : ℕ, v202Gamma D ≤ (2:ℝ)^k ∧ (2*k+1:ℝ) ≤ 43*v116SparseLog D ∧ 1 ≤ v116SparseLog D := by
  let x := v202Dim d*D.ν/D.μ
  have hx : 0 < x := by dsimp [x,v202Dim]; have hν := H.nu_ge; have hμ := H.mu_pos; positivity
  have hG : v202Gamma D = 1000000*x := by dsimp [v202Gamma,x]; ring
  have hGp : 0 < v202Gamma D := by rw [hG]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let k := ⌈Real.log (v202Gamma D)/Real.log 2⌉₊
  have hceil : Real.log (v202Gamma D)/Real.log 2 ≤ (k:ℝ) := Nat.le_ceil _
  have hp : v202Gamma D ≤ (2:ℝ)^k := by
    by_contra h
    have hh := Real.log_lt_log (by positivity : 0 < (2:ℝ)^k) (lt_of_not_ge h)
    rw [Real.log_pow] at hh
    have h := (div_le_iff₀ hl2).mp hceil
    nlinarith only [hh,h]
  have hx1 : 1 ≤ x := by
    apply (le_div_iff₀ H.mu_pos).mpr
    have hd : 1 ≤ v202Dim d := by unfold v202Dim; nlinarith [show 0 ≤ (d:ℝ) by positivity]
    have hn := mul_le_mul_of_nonneg_right hd (show 0 ≤ D.ν by linarith [H.nu_ge])
    nlinarith only [H.mu_le,H.nu_ge,hn]
  have hlog0 : 0 ≤ Real.log (v202Gamma D)/Real.log 2 := by
    apply div_nonneg _ hl2.le
    apply Real.log_nonneg
    rw [hG]
    linarith only [hx1]
  have hk : (k:ℝ) < Real.log (v202Gamma D)/Real.log 2+1 := Nat.ceil_lt_add_one hlog0
  have hlc : Real.log 1000000 ≤ 20*Real.log 2 := by
    have h := Real.log_le_log (by norm_num : 0 < (1000000:ℝ)) (by norm_num : (1000000:ℝ) ≤ 2^20)
    rwa [Real.log_pow] at h
  have hlx : Real.log x ≤ Real.log (2+x) := Real.log_le_log hx (by linarith)
  have hell : v116SparseLog D = 1+Real.log (2+x)/Real.log 2 := rfl
  have he1 : 1 ≤ v116SparseLog D := by
    rw [hell]
    have h := div_nonneg (Real.log_nonneg (by linarith : 1 ≤ 2+x)) hl2.le
    linarith
  have hlog : Real.log (v202Gamma D)/Real.log 2 ≤ 20+Real.log (2+x)/Real.log 2 := by
    rw [hG,Real.log_mul (by norm_num : (1000000:ℝ) ≠ 0) hx.ne']
    apply (div_le_iff₀ hl2).mpr
    have he := (div_mul_cancel₀ (Real.log (2+x)) hl2.ne')
    nlinarith only [hlc,hlx,he]
  refine ⟨k,hp,?_,he1⟩
  rw [hell] at he1 ⊢
  linarith only [hk,hlog,he1]

/-- Thin an actual occupied second range; every chosen scale has a
witness tuple. No separate nonemptiness or count oracle is required. -/
theorem v203_actual_translators {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (H : V116SparseHypotheses D Cres gap) (B : Finset ℤ) (δ ρ : ℝ)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hocc : ∀ s ∈ B, 0 < D.count s)
    (hB : ρ/(8*δ) ≤ (B.card:ℝ)) :
    ∃ P : Finset ℤ, P ⊆ B ∧ P.Nonempty ∧
      (∀ s ∈ P, (D.tuples s).Nonempty) ∧
      (∀ s ∈ P, ∀ t ∈ P, t < s → v202Gamma D*D.radius t ≤ D.radius s) ∧
      ρ/(344*δ*v116SparseLog D) ≤ (P.card:ℝ) := by
  classical
  obtain ⟨k,hΓ,hk,hell⟩ := v203_log_thinning D Cres gap H
  obtain ⟨P,hP,hsep,hcount⟩ := v149_thin_scales B k
  have hc : (B.card:ℝ) ≤ (P.card:ℝ)*(2*(k:ℝ)+1) := by exact_mod_cast hcount
  have hp := mul_le_mul_of_nonneg_left hk (show 0 ≤ (P.card:ℝ) by positivity)
  have hd : 0 < 344*δ*v116SparseLog D := by positivity
  have hmass : ρ/(344*δ*v116SparseLog D) ≤ (P.card:ℝ) := by
    apply (div_le_iff₀ hd).mpr
    have h1 := (div_le_iff₀ (show 0 < 8*δ by positivity)).mp (hB.trans (hc.trans hp))
    nlinarith only [h1]
  refine ⟨P,hP,Finset.card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < ρ/(344*δ*v116SparseLog D)) hmass)),?_,?_,hmass⟩
  · intro s hs
    exact Finset.card_pos.mp (hocc s (hP hs))
  · intro s hs t ht hst
    have hsep' := hsep s hs t ht (ne_of_gt hst)
    rw [abs_of_nonneg (by omega : 0 ≤ s-t)] at hsep'
    have hr : 0 ≤ D.radius t := by unfold V116ProgressionData.radius; have hh := H.radius_pos; positivity
    exact (mul_le_mul_of_nonneg_right hΓ hr).trans (v149_radius_gap D s t k H.radius_pos (by omega))

end OpenAI086
