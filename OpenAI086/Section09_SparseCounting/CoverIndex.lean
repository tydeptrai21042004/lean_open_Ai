import OpenAI086.Section09_SparseCounting.KeyRanges

/-! V203: turn the per-block cover list into the actual finite index
family consumed by global occurrence accounting. The chosen common
cover budget is independent of every label and scale cardinality. -/
namespace OpenAI086

noncomputable def v203CoverBudget (L κ : ℝ) : ℕ := ⌈20480000*(L/κ)^6⌉₊

theorem v203_cover_budget_bounds (L κ : ℝ) (hL : 1 ≤ L) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    1 ≤ (v203CoverBudget L κ:ℝ) ∧
    5*(L/κ) ≤ (v203CoverBudget L κ:ℝ) ∧
    20480000*(L/κ)^5 ≤ (v203CoverBudget L κ:ℝ) ∧
    (v203CoverBudget L κ:ℝ) ≤ 20480001*(L/κ)^6 := by
  have hx : 1 ≤ L/κ := (le_div_iff₀ hκ).mpr (by linarith)
  have hx0 : 0 ≤ L/κ := by linarith
  have h5 : 1 ≤ (L/κ)^5 := one_le_pow₀ hx
  have h6 : 1 ≤ (L/κ)^6 := one_le_pow₀ hx
  have h56 : (L/κ)^5 ≤ (L/κ)^6 := by
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ (L/κ)^5 by positivity)]
  have h16 : L/κ ≤ (L/κ)^6 := by
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right h5 hx0]
  have hlo : 20480000*(L/κ)^6 ≤ (v203CoverBudget L κ:ℝ) := Nat.le_ceil _
  have hhi : (v203CoverBudget L κ:ℝ) < 20480000*(L/κ)^6+1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [hlo,hhi,h56,h16,h6,hx0]

/-- Every core role has two other core roles and an excluded role. -/
theorem v203_other_roles (core : Finset V116Role) (hcard : core.card=3 ∨ core.card=4)
    (i : V116Role) (hi : i ∈ core) :
    ∃ j k l : V116Role, j ∈ core ∧ k ∈ core ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  classical
  have h : 1 < (core.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    rcases hcard with h | h <;> omega
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp h
  have hj' := Finset.mem_erase.mp hj
  have hk' := Finset.mem_erase.mp hk
  have hT : ({i,j,k}:Finset V116Role).card=3 := by simp [Ne.symm hj'.1,Ne.symm hk'.1,hjk]
  have hl : ∃ l : V116Role, l ∉ ({i,j,k}:Finset V116Role) := by
    by_contra! hn
    have he : ({i,j,k}:Finset V116Role) = Finset.univ := by ext x; simp [hn x]
    rw [he] at hT
    norm_num at hT
  obtain ⟨l,hl⟩ := hl
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
  exact ⟨j,k,l,hj'.2,hk'.2,Ne.symm hj'.1,Ne.symm hk'.1,hjk,hl.1,hl.2.1,hl.2.2⟩

/-- One actual rounded block/role has an indexed cover with the same
residual mass bound as its unpadded cover list. -/
theorem v203_rounded_block_cover_index {d : ℕ} (D : V116ProgressionData d) (Cres h : ℝ)
    (H : V116SparseHypotheses D Cres) (hc : 0 < Cres) (G : V147GridBudget D h)
    (S : Finset ℤ) (hS : S ⊆ D.scales) (i : V116Role) (hi : i ∈ D.core)
    (κ R : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 < R)
    (hupper : ∀ s ∈ S, D.radius s ≤ R) (hsmall : h ≤ 2*D.ν*R) :
    let E := v147GridData D h
    let K := v203CoverBudget D.L κ
    ∃ C : Fin K → Finset ℝ,
      (∀ a : Fin K, C a ⊆ E.labels i ∧ ∃ P : Finset ℝ,
        (P.card:ℝ) ≤ (K:ℝ)*E.M ∧ v133Diff (C a) ⊆
          v120Sumset P (v127PaperU E.zeta h (v202N E.B) (v202K h E.ν R) 2)) ∧
      (∑ s ∈ S, (((E.tuples s).filter (fun a => ¬ ∃ k : Fin K, a i ∈ C k)).card:ℝ)) ≤ κ*E.M^2 := by
  classical
  dsimp only
  let E := v147GridData D h
  let K := v203CoverBudget D.L κ
  let N := v202N E.B
  let W := v202K h E.ν R
  have HE := v147_grid_hypotheses D Cres h H hc G
  obtain ⟨j,k,l,hj,hk,hij,hik,hjk,hli,hlj,hlk⟩ := v203_other_roles D.core H.core_card i hi
  have hN : 24*D.B ≤ (N:ℝ) := by
    have hb := (v202_N_bounds D.B H.B_ge).2.1
    change 24*D.B ≤ (v202N D.B:ℝ)
    linarith only [hb,H.B_ge]
  have hW : 8*D.ν*R ≤ h*(W:ℝ) := by
    have hw := (v202_K_bounds h E.ν R G.positive HE.nu_ge hR hsmall).2.1
    change 16*(2*D.ν)*R ≤ h*(W:ℝ) at hw
    nlinarith only [hw,mul_nonneg (show 0 ≤ D.ν by linarith [H.nu_ge]) hR.le]
  obtain ⟨ps,A,hA,hm,hps,hcov,hbudget⟩ := v148_grid_block_covers D Cres h H hc G S hS i j k l
    hi hj hk hij hik hjk hli hlj hlk κ R hκ hR.le hupper N W hN hW
  obtain ⟨hK1,hKlen,hKcent,hKmax⟩ := v203_cover_budget_bounds D.L κ H.L_ge hκ hκ1
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one H.M_ge
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one H.L_ge
  have hlen : ps.length ≤ K := by
    change (ps.length:ℝ)*((κ/D.L)*D.M/5) ≤ D.M at hbudget
    have ht : (ps.length:ℝ) ≤ 5*(D.L/κ) := by
      apply (mul_le_mul_right (show 0 < (κ/D.L)*D.M/5 by positivity)).mp
      have he : 5*(D.L/κ)*((κ/D.L)*D.M/5)=D.M := by field_simp [hκ.ne',hL.ne'] <;> ring
      rwa [he]
    exact_mod_cast ht.trans hKlen
  let C : Fin K → Finset ℝ := v203Padded ps K
  refine ⟨C,?_,?_⟩
  · intro a
    by_cases ha : a.val < ps.length
    · have hCa : C a = ps.get ⟨a.val,ha⟩ := by simp [C,v203Padded,ha]
      obtain ⟨hsub,P,hcard,hcover⟩ := hps _ (List.get_mem ps ⟨a.val,ha⟩)
      rw [hCa]
      refine ⟨hsub,P,?_,hcover⟩
      have he : D.M^4/((κ/D.L)^5*D.M^3/(8*1600^2)) = 20480000*(D.L/κ)^5*D.M := by
        field_simp [hκ.ne',hL.ne',hM.ne'] <;> ring
      change (P.card:ℝ) ≤ D.M^4/((κ/D.L)^5*D.M^3/(8*1600^2)) at hcard
      rw [he] at hcard
      exact hcard.trans (mul_le_mul_of_nonneg_right hKcent hM.le)
    · have hCa : C a = ∅ := by simp [C,v203Padded,ha]
      rw [hCa]
      refine ⟨Finset.empty_subset _,∅,?_,?_⟩
      · simp; positivity
      · simp [v133Diff,v120Sumset]
  · apply le_trans _ hm
    apply Finset.sum_le_sum
    intro s hs
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro a ha
    obtain ⟨hat,hn⟩ := Finset.mem_filter.mp ha
    have hal := (HE.tuple_labels s (hS hs) a hat).1 i hi
    refine (v124_restrict_mem E _ s a).mpr ⟨hat,?_⟩
    rcases hcov (a i) hal with hmem | ⟨P,hP,hmem⟩
    · exact hmem
    · exact (hn ((v203_padded_union ps K hlen (a i)).mpr ⟨P,hP,hmem⟩)).elim

end OpenAI086
