import OpenAI086.Section09_SparseCounting.GlobalMass

/-! Instantiate the actual grid widths and derive the separation reserve
for the anchor translates. The remaining slab and output geometry is not
assumed to follow from this anchor estimate alone. -/
namespace OpenAI086

noncomputable def v200Width (h x : ℝ) : ℤ := Int.ceil (x/h)

theorem v200_width_bounds (h x : ℝ) (hh : 0 < h) (hx : 0 ≤ x) :
    0 ≤ v200Width h x ∧ x ≤ h*(v200Width h x:ℝ) ∧ h*(v200Width h x:ℝ) < x+h := by
  have hlo := Int.le_ceil (x/h)
  have hhi := Int.ceil_lt_add_one (x/h)
  have hn : 0 ≤ (v200Width h x:ℝ) := (div_nonneg hx hh.le).trans hlo
  refine ⟨by exact_mod_cast hn,?_,?_⟩
  · have h := (div_le_iff₀ hh).mp hlo
    simpa [v200Width,mul_comm] using h
  · have h := (lt_div_iff₀ hh).mp (show (Int.ceil (x/h):ℝ) < (x+h)/h by
        rw [add_div,div_self hh.ne']; exact hhi)
    simpa [v200Width,mul_comm] using h

/-- A difference between two anchor translates in the same finite
neighborhood lies in the double-width neighborhood. -/
theorem v200_neighborhood_sub {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ)
    (N K H : ℤ) (x y : ℝ) (hx : x ∈ v127PaperU ζ h N K H)
    (hy : y ∈ v127PaperU ζ h N K H) : x-y ∈ v127PaperU ζ h N K (H+H) := by
  unfold v127PaperU at *
  rw [sub_eq_add_neg]
  exact v127_add _ _ H H x (-y) hx (v127_neg _ _ H y hy)

/-- Quantitative separation of distinct anchors for the actual finite
neighborhood used in the small-growth construction. -/
theorem v200_anchor_reserve {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (HD : V116SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i : Fin 4) (hi : i ∈ D.core) (R h : ℝ) (hR : ∀ s ∈ S, R ≤ D.radius s)
    (hSig : 0 ≤ D.Sig) (hh : 0 ≤ h) (N K H : ℤ)
    (hQ : 6*(((H+H)*N:ℤ):ℝ) ≤ D.Q) (hE : h*(((H+H)*K:ℤ):ℝ) ≤ D.Sig*R)
    (a b : ℝ) (ha : a ∈ v136Anchors D S i) (hb : b ∈ v136Anchors D S i)
    (hab : a ≠ b) : a-b ∉ v127PaperU D.zeta h N K (H+H) := by
  intro hm
  obtain ⟨n,k,hn,hk,he⟩ := v151_paperU_elim D.zeta h N K (H+H) (a-b) hm
  let j : Fin d → ℤ := fun z => -6*n z
  have hj : v116ShiftBound j D.Q := by
    intro z
    have hz : |(n z:ℝ)| ≤ (((H+H)*N:ℤ):ℝ) := by exact_mod_cast hn z
    dsimp [j]
    push_cast
    rw [abs_mul,abs_neg]
    norm_num
    exact (mul_le_mul_of_nonneg_left hz (by norm_num)).trans hQ
  have hshift : v116Shift j D.zeta = -6*v116Shift n D.zeta := by
    simp [j,v116Shift,Int.cast_mul,Finset.mul_sum,mul_assoc]
  have hsep := v136_anchor_separated D Cres HD S hS i hi R hR hSig a b ha hb hab j hj
  rw [hshift,show a-b + -6*v116Shift n D.zeta = h*(k:ℝ) by linarith only [he]] at hsep
  have hk' : |(k:ℝ)| ≤ (((H+H)*K:ℤ):ℝ) := by exact_mod_cast hk
  have hbound : |h*(k:ℝ)| ≤ D.Sig*R := by
    rw [abs_mul,abs_of_nonneg hh]
    exact (mul_le_mul_of_nonneg_left hk' hh).trans hE
  exact (not_lt_of_ge hbound) hsep

end OpenAI086
