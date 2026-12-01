import OpenAI086.Section09_SparseCounting.SumsetCovers

/-! V129–V130: actual progression residuals and the final geometry
interface. The construction of a slab cover for every future combination
and the transport to rounded tuples remain open. -/
namespace OpenAI086

noncomputable def v129Form (T : Finset V116Role) (l : V116Role) (a : V116Tuple) : ℝ :=
  ∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i

noncomputable def v129Residual {d : ℕ} (D : V116ProgressionData d) (T : Finset V116Role)
    (l : V116Role) (a : V116Tuple) (n : Fin d → ℤ) : ℝ :=
  v129Form T l a+36*v116Shift n D.zeta

/-- The actual residual identity on translated outputs. -/
theorem v129_residual_difference {d : ℕ} (D : V116ProgressionData d) (T : Finset V116Role)
    (l : V116Role) (a b f g : V116Tuple) (n1 n2 n3 n4 : Fin d → ℤ) :
    v129Residual D T l (fun i => a i-b i+f i-g i) (fun j => n1 j-n2 j+n3 j-n4 j) =
      v129Residual D T l a n1-v129Residual D T l b n2+
        v129Residual D T l f n3-v129Residual D T l g n4 := by
  unfold v129Residual v129Form
  rw [v117_four_shift]
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

/-- The dominant translator yields a genuine annular output difference.
All three smaller residuals must fit the required reserve. -/
theorem v129_output_annulus {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres) (T : Finset V116Role) (l : V116Role)
    (a b f g : V116Tuple) (n1 n2 n3 n4 : Fin d → ℤ) (s : ℤ)
    (hlo : D.μ*D.radius s ≤ v129Residual D T l a n1)
    (hhi : v129Residual D T l a n1 ≤ D.ν*D.radius s)
    (hsmall : |v129Residual D T l b n2|+|v129Residual D T l f n3|+
      |v129Residual D T l g n4| ≤ D.μ*D.radius s/10) :
    9*D.μ*D.radius s/10 ≤ |v129Residual D T l (fun i => a i-b i+f i-g i)
      (fun j => n1 j-n2 j+n3 j-n4 j)| ∧
    |v129Residual D T l (fun i => a i-b i+f i-g i)
      (fun j => n1 j-n2 j+n3 j-n4 j)| ≤ 2*D.ν*D.radius s := by
  have hr : 0 < D.radius s := by unfold V116ProgressionData.radius; have h := H.radius_pos; positivity
  rw [v129_residual_difference]
  exact v121_annular_difference _ _ _ _ D.μ D.ν (D.radius s) H.mu_pos (H.mu_le.trans H.nu_ge) hr hlo hhi hsmall

/-- Same-box membership gives a pure shift plus the sum of the scalar
errors. The role coefficient is an integer, so no division of a shift
is hidden in this step. -/
theorem v129_box_linear_identity {d : ℕ} (D : V116ProgressionData d)
    (T : Finset V116Role) (l : V116Role) (x : V116Tuple)
    (n : V116Role → Fin d → ℤ) (u : V116Tuple) (m : Fin d → ℤ)
    (hx : ∀ i ∈ T, x i=6*v116Shift (n i) D.zeta+u i) :
    v129Residual D T l x m =
      v116Shift (fun j => 6*(∑ i ∈ T, ((i.val:ℤ)-(l.val:ℤ))*n i j)+36*m j) D.zeta+
      v129Form T l u := by
  have hform : v129Form T l x =
      6*(∑ j : Fin d, (∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ))*D.zeta j)+v129Form T l u := by
    unfold v129Form
    calc
      _ = ∑ i ∈ T, (((i.val:ℝ)-(l.val:ℝ))*(6*v116Shift (n i) D.zeta+u i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hx i hi]
      _ = 6*(∑ i ∈ T, ∑ j : Fin d, (((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ))*D.zeta j)+
        ∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*u i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold v116Shift
        have he : ((i.val:ℝ)-(l.val:ℝ))*(6*∑ j, (n i j:ℝ)*D.zeta j) =
            ∑ j, 6*(((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ))*D.zeta j := by
          rw [← mul_assoc,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [mul_add,he]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
  unfold v129Residual
  rw [hform]
  have hshift : v116Shift (fun j => 6*(∑ i ∈ T, ((i.val:ℤ)-(l.val:ℤ))*n i j)+36*m j) D.zeta =
      6*(∑ j : Fin d, (∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*(n i j:ℝ))*D.zeta j)+36*v116Shift m D.zeta := by
    unfold v116Shift
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [hshift]
  ring

/-- Main different-translator contradiction: combine the actual
annular identity with the same-box shift witness and the pure gap.
The size of the combined shift and the scalar error are obligations
of the geometric cover construction. -/
theorem v129_no_box_collision {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres) (s : ℤ) (hs : s ∈ D.scales)
    (hocc : (D.tuples s).Nonempty) (T : Finset V116Role) (l : V116Role)
    (a b f g : V116Tuple) (n1 n2 n3 n4 : Fin d → ℤ)
    (hlo : D.μ*D.radius s ≤ v129Residual D T l a n1)
    (hhi : v129Residual D T l a n1 ≤ D.ν*D.radius s)
    (hsmall : |v129Residual D T l b n2|+|v129Residual D T l f n3|+
      |v129Residual D T l g n4| ≤ D.μ*D.radius s/10)
    (n : V116Role → Fin d → ℤ) (u : V116Tuple)
    (hx : ∀ i ∈ T, a i-b i+f i-g i=6*v116Shift (n i) D.zeta+u i)
    (hn : v116ShiftBound (fun j => 6*(∑ i ∈ T, ((i.val:ℤ)-(l.val:ℤ))*n i j)+
        36*(n1 j-n2 j+n3 j-n4 j)) D.Q)
    (hu : |v129Form T l u| ≤ D.μ*D.radius s/10) : False := by
  obtain ⟨ha,hb⟩ := v129_output_annulus D Cres H T l a b f g n1 n2 n3 n4 s hlo hhi hsmall
  exact v121_gap_excludes_collision D Cres H s hs hocc _ _ _ hn ha hb hu
    (v129_box_linear_identity D T l _ n u _ hx)

/-- Assemble a geometric combination using a genuine finite box
assignment, not a separately assumed bound on q*|F|. The existence
and quantitative size of those boxes must still be established. -/
theorem v130_combination_from_boxes {A B K : Type*} (T : Finset A) (F : Finset B)
    (Boxes : Finset K) (box : A × B → K)
    (hbox : ∀ a ∈ T, ∀ b ∈ F, box (a,b) ∈ Boxes)
    (hsep : ∀ a ∈ T, ∀ b ∈ F, ∀ c ∈ T, ∀ e ∈ F, box (a,b)=box (c,e) → a=c ∧ b=e)
    (ρ δ ell L K1 M c C : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) (hell : 0 < ell)
    (hL : 0 < L) (hK : 0 ≤ K1) (hM : 0 < M) (hc : 0 < c) (hC : 0 ≤ C)
    (hq : c*ρ/(δ*ell) ≤ (T.card:ℝ)) (hF : c*ρ*M^2/L ≤ (F.card:ℝ))
    (hslab : (Boxes.card:ℝ) ≤ C*K1^7*(L/ρ)^8*M^2) :
    ρ^10 ≤ (C/c^2)*δ*ell*K1^7*L^9 := by
  have hb := v121_box_count T F Boxes box hbox hsep
  have hb' : (T.card:ℝ)*(F.card:ℝ) ≤ (Boxes.card:ℝ) := by exact_mod_cast hb
  exact v122_combination_tenth_power ρ δ ell L K1 M c C T.card F.card
    hρ hδ hell hL hK hM hc hC hq hF (hb'.trans hslab)

end OpenAI086
