import OpenAI086.Section09_SparseCounting.UniformReserves

/-! V202: obtain the actual per-role growth witnesses for a future cover
piece. The input is the constructed difference cover and the first-range
occurrences, not an independently supplied small-growth oracle. -/
namespace OpenAI086

variable {gap : ℝ}

/-- All anchors in the first range are genuine labels of that role. -/
theorem v202_anchor_label_subset {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (HD : V116SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i : V116Role) (hi : i ∈ D.core) : v136Anchors D S i ⊆ D.labels i := by
  intro a ha
  obtain ⟨s,hs,u,hu,he⟩ := (v136_anchor_mem D S i a).mp ha
  rw [← he]
  exact (HD.tuple_labels s (hS hs) u hu).1 i hi

/-- Use the first-range mass and the actual cover piece to construct X,Y
and all additive sumset covers. The common reserves are obtained from
V202, and the growth scale is selected from the actual finite boxes. -/
theorem v202_role_growth {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (HD : V116SparseHypotheses D Cres gap) (hC : 2000000 ≤ Cres)
    (S : Finset ℤ) (hS : S ⊆ D.scales) (i j : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (ρ K1 R Rf Ri h : ℝ) (hρ : 0 < ρ) (hK1 : 1 ≤ K1)
    (hR : 0 < R) (hRi : 0 < Ri) (hiR : Ri ≤ Rf) (hfuture : Rf ≤ R)
    (hh : 0 < h) (hsmall : h ≤ D.ν*Ri) (hRanchor : ∀ s ∈ S, R ≤ D.radius s)
    (hmass : ρ*D.M^2/8 ≤ ∑ s ∈ S, (D.count s:ℝ))
    (B P : Finset ℝ) (hAB : v136Anchors D S i ⊆ B)
    (hP : (P.card:ℝ) ≤ K1*D.M)
    (hcover : v133Diff B ⊆ v120Sumset P (v127PaperU D.zeta h (v202N D.B) (v202K h D.ν Ri) 2)) :
    let r := 16*K1*D.L/ρ
    let A := 13200*v202Dim d*D.B
    let E := 6800*v202Dim d*D.ν*Rf
    let N := v202N D.B
    let K := v202K h D.ν Ri
    ∃ (J : ℤ) (X Y P2 : Finset ℝ),
      0 ≤ J ∧ 0 ≤ N ∧ 0 ≤ K ∧
      (((J+J)*N:ℤ):ℝ) ≤ A ∧ h*(((J+J)*K:ℤ):ℝ) ≤ E ∧
      X.Nonempty ∧ Y ⊆ X ∧ (X.card:ℝ) ≤ D.M*(Y.card:ℝ) ∧
      (∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ v127PaperU D.zeta h N K J) ∧
      ((v120Sumset X ((v120IterSum B 3).image Neg.neg)).card:ℝ) ≤ r^3*(X.card:ℝ) ∧
      (P2.card:ℝ) ≤ r^2*D.M ∧ v120IterSum B 2 ⊆ v120Sumset P2 (v127PaperU D.zeta h N K J) := by
  classical
  dsimp only
  let N := v202N D.B
  let K := v202K h D.ν Ri
  let r := 16*K1*D.L/ρ
  let A := 13200*v202Dim d*D.B
  let E := 6800*v202Dim d*D.ν*Rf
  let anchors := v136Anchors D S i
  have hM : 0 < D.M := lt_of_lt_of_le zero_lt_one HD.M_ge
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one HD.L_ge
  have hK1n : 0 ≤ K1 := by linarith
  have hv0 : 0 ≤ D.ν := by linarith [HD.nu_ge]
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hn : 0 ≤ N := (v202_N_bounds D.B HD.B_ge).1
  have hk : 0 ≤ K := (v202_K_bounds h D.ν Ri hh HD.nu_ge hRi hsmall).1
  let w : Fin (d+1) → ℤ := Fin.cases K (fun _ : Fin d => N)
  let lam : Fin (d+1) → ℝ := Fin.cases h (fun u : Fin d => 6*D.zeta u)
  have hw : ∀ u, 0 ≤ w u := by
    intro u
    refine Fin.cases ?_ (fun v => ?_) u
    · exact hk
    · exact hn
  obtain ⟨H,hH,hHcap,hgrowth⟩ := v127_paper_small_growth w lam hw
  have hJ0 : 0 ≤ (H:ℤ)+(H:ℤ) := by positivity
  have hN0 : 0 ≤ (N:ℝ) := by exact_mod_cast hn
  have hK0 : 0 ≤ (K:ℝ) := by exact_mod_cast hk
  obtain ⟨hn4,hk4⟩ := v202_double_box_bounds d D.B h D.ν Ri Rf H HD.B_ge hh HD.nu_ge hRi hsmall hiR hHcap
  change (((4*(H:ℤ))*N:ℤ):ℝ) ≤ A at hn4
  change h*(((4*(H:ℤ))*K:ℤ):ℝ) ≤ E at hk4
  have hn2 : ((((H:ℤ)+(H:ℤ))*N:ℤ):ℝ) ≤ A := by
    push_cast at hn4 ⊢
    nlinarith only [hn4,show 0 ≤ (H:ℝ)*(N:ℝ) by positivity]
  have hk2 : h*((((H:ℤ)+(H:ℤ))*K:ℤ):ℝ) ≤ E := by
    push_cast at hk4 ⊢
    nlinarith only [hk4,show 0 ≤ h*(H:ℝ)*(K:ℝ) by positivity]
  obtain ⟨_,hE0,hSig,hQ,_,_,herr⟩ := v202_shared_reserves D Cres gap HD hC R Rf hR (hRi.le.trans hiR) hfuture
  change 6*A ≤ D.Q at hQ
  change 0 ≤ E at hE0
  change 2*(2*D.ν*R+6*E)+E ≤ D.Sig*R at herr
  have hE : E ≤ D.Sig*R := by nlinarith only [herr,hE0,show 0 ≤ D.ν*R by positivity]
  have hsep : ∀ a ∈ anchors, ∀ b ∈ anchors, a ≠ b →
      a-b ∉ v127U w lam ((H:ℤ)+(H:ℤ)) := by
    intro a ha b hb hab
    exact v200_anchor_reserve D Cres gap HD S hS i hi R h hRanchor hSig hh.le N K H
      (by nlinarith only [hn2,hQ]) (hk2.trans hE) a b ha hb hab
  have hcount := v136_anchor_count D Cres HD i j hi hj hij S hS ρ hmass
  change ρ*D.M/(8*D.L) ≤ (anchors.card:ℝ) at hcount
  have hcardpos : 0 < (anchors.card:ℝ) := lt_of_lt_of_le (by positivity) hcount
  have ha : anchors.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcardpos)
  have hAM : (anchors.card:ℝ) ≤ D.M :=
    (show (anchors.card:ℝ) ≤ (D.labels i).card by
      exact_mod_cast Finset.card_le_card (v202_anchor_label_subset D Cres HD S hS i hi)).trans (HD.label_bound i hi)
  have hfactor : 2*(P.card:ℝ) ≤ r*(anchors.card:ℝ) := by
    have hprod := mul_le_mul_of_nonneg_left hcount hr
    have he : r*(ρ*D.M/(8*D.L)) = 2*K1*D.M := by
      dsimp [r]
      field_simp [hρ.ne',hL.ne'] <;> ring
    rw [he] at hprod
    linarith only [hP,hprod]
  obtain ⟨X,Y,hX,_,hY,hYM,hYdiff,hg,hcov⟩ :=
    v139_actual_sumset_covers w lam H anchors B P D.M r hM hr ha hAM (by positivity) hw
      hAB hsep hcover hgrowth hfactor
  obtain ⟨P2,_,hP2,hcov2⟩ := hcov 2
  refine ⟨(H:ℤ)+(H:ℤ),X,Y,P2,hJ0,hn,hk,?_,?_,hX,hY,hYM,hYdiff,hg 3,hP2,hcov2⟩
  · convert hn4 using 1 <;> ring
  · convert hk4 using 1 <;> ring

end OpenAI086
