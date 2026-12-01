import OpenAI086.Section09_SparseCounting.CountingBlocks

/-! V118: finite maximal packings and the four-color difference cover.
The paper's finite-grid reduction is not assumed proved here. These
lemmas work over real differences and finite sets of color witnesses. -/
namespace OpenAI086

variable {gap : ℝ}

/-- A maximal separated set with a covering property, constructed by
finite induction rather than assuming a maximal packing exists. -/
theorem v118_finite_packing {A : Type*} (S : Finset A) (near : A → A → Prop)
    (hrefl : ∀ x, near x x) (hsym : ∀ x y, near x y → near y x) :
    ∃ P : Finset A, P ⊆ S ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ near x y) ∧
      (∀ x ∈ S, ∃ y ∈ P, near x y) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨P,hPS,hsep,hcover⟩ := ih
    by_cases hc : ∃ y ∈ P, near a y
    · refine ⟨P, ?_, hsep, ?_⟩
      · intro x hx
        exact Finset.mem_insert_of_mem (hPS hx)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hc
        · exact hcover x hx
    · refine ⟨insert a P, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hPS hx)
      · intro x hx y hy hxy hnear
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hxy rfl
          · exact hc ⟨y,hy,hnear⟩
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hc ⟨x,hx,hsym _ _ hnear⟩
          · exact hsep x hx y hy hxy hnear
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨a,Finset.mem_insert_self _ _,hrefl a⟩
        · obtain ⟨y,hy,hxy⟩ := hcover x hx
          exact ⟨y,Finset.mem_insert_of_mem hy,hxy⟩

/-- A finite disjoint family of witness sets uses at most the cardinality
of its common universe. Proof by exchanging two finite indicator sums. -/
theorem v118_disjoint_witness_budget {A C : Type*} (P : Finset A)
    (T : Finset C) (W : A → Finset C)
    (hsub : ∀ a ∈ P, W a ⊆ T)
    (hdis : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (W a) (W b)) :
    (∑ a ∈ P, ((W a).card:ℝ)) ≤ (T.card:ℝ) := by
  classical
  have he (a : A) (ha : a ∈ P) : ((W a).card:ℝ) =
      ∑ c ∈ T, if c ∈ W a then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hf : T.filter (fun c => c ∈ W a) = W a := by
      ext c
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨hsub a ha h,h⟩⟩
    rw [hf]
    simp
  have hone (c : C) : (∑ a ∈ P, if c ∈ W a then (1:ℝ) else 0) ≤ 1 := by
    rw [← Finset.sum_filter]
    let F := P.filter (fun a => c ∈ W a)
    have hcard : F.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      by_contra hn
      exact (Finset.disjoint_left.mp (hdis a ha'.1 b hb'.1 hn)) ha'.2 hb'.2
    simpa [F] using (show (F.card:ℝ) ≤ 1 by exact_mod_cast hcard)
  calc
    _ = ∑ a ∈ P, ∑ c ∈ T, if c ∈ W a then (1:ℝ) else 0 := Finset.sum_congr rfl he
    _ = ∑ c ∈ T, ∑ a ∈ P, if c ∈ W a then (1:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _c ∈ T, (1:ℝ) := Finset.sum_le_sum (fun c _ => hone c)
    _ = _ := by simp

/-- Exact difference-cover argument: two packed points cannot use one
color word when both of their residuals belong to the small neighborhood. -/
theorem v118_color_difference_cover {C : Type*} (S : Finset ℝ)
    (T : Finset C) (W : ℝ → Finset C) (q : C → ℝ) (U : Set ℝ)
    (hzero : (0:ℝ) ∈ U) (hsym : ∀ x ∈ U, -x ∈ U)
    (hsub : ∀ x ∈ S, W x ⊆ T) (k : ℝ) (hk : 0 < k)
    (hcount : ∀ x ∈ S, k ≤ ((W x).card:ℝ))
    (hwit : ∀ x ∈ S, ∀ c ∈ W x, x-q c ∈ U) :
    ∃ P : Finset ℝ, P ⊆ S ∧ (P.card:ℝ) ≤ T.card/k ∧
      (∀ x ∈ S, ∃ y ∈ P, ∃ u ∈ U, ∃ v ∈ U, x-y=u-v) := by
  classical
  let near : ℝ → ℝ → Prop := fun x y => ∃ u ∈ U, ∃ v ∈ U, x-y=u-v
  obtain ⟨P,hPS,hsep,hcover⟩ := v118_finite_packing S near
    (fun x => ⟨0,hzero,0,hzero,by ring⟩)
    (by
      intro x y h
      obtain ⟨u,hu,v,hv,he⟩ := h
      exact ⟨v,hv,u,hu,by linarith⟩)
  have hdis : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint (W x) (W y) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro c hcx hcy
    exact hsep x hx y hy hxy ⟨x-q c,hwit x (hPS hx) c hcx,
      y-q c,hwit y (hPS hy) c hcy,by ring⟩
  have hbudget := v118_disjoint_witness_budget P T W (fun x hx => hsub x (hPS hx)) hdis
  have hlow : (P.card:ℝ)*k ≤ ∑ x ∈ P, ((W x).card:ℝ) := by
    calc
      _ = ∑ _x ∈ P, k := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => hcount x (hPS hx))
  exact ⟨P,hPS,(le_div_iff₀ hk).mpr (hlow.trans hbudget),hcover⟩

/-- The actual horizontal neighborhood, before choosing a fine grid.
This is a set rather than a finite cardinality model. -/
def v118Neighborhood {d : ℕ} (ζ : Fin d → ℝ) (B W : ℝ) : Set ℝ :=
  {x | ∃ n : Fin d → ℤ, v116ShiftBound n B ∧ ∃ u : ℝ, |u| ≤ W ∧ x = 6*v116Shift n ζ+u}

/-- Normalize the actual four-edge witness by the nonzero progression
coefficient. The shift remains integral and costs at most 24B. -/
theorem v118_normalize_difference {d : ℕ} (i l : V116Role) (hil : i ≠ l)
    (ζ : Fin d → ℝ) (B W x C q : ℝ) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (n : Fin d → ℤ) (hn : v116ShiftBound n (4*B))
    (he : |((i.val:ℝ)-(l.val:ℝ))*x+C*q+36*v116Shift n ζ| ≤ W) :
    x + C*q/((i.val:ℝ)-(l.val:ℝ)) ∈ v118Neighborhood ζ (24*B) W := by
  obtain ⟨m,hm,hmA,hA⟩ := v117_role_divisor i l hil
  let A : ℝ := (i.val:ℝ)-(l.val:ℝ)
  have ha : A ≠ 0 := by
    intro hz
    change 1 ≤ |A| at hA
    simp [hz] at hA
  let n' : Fin d → ℤ := fun j => -m*n j
  have hn' : v116ShiftBound n' (24*B) := by
    intro j
    have hm' : |(m:ℝ)| ≤ 6 := by exact_mod_cast hm
    change |(((-m)*n j:ℤ):ℝ)| ≤ 24*B
    push_cast
    rw [abs_mul,abs_neg]
    calc
      _ ≤ 6*(4*B) := mul_le_mul hm' (hn j) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hshift : v116Shift n' ζ = -(m:ℝ)*v116Shift n ζ := by
    simp only [n',v116Shift,Int.cast_mul,Int.cast_neg,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let e := A*x+C*q+36*v116Shift n ζ
  have he' : |e| ≤ W := he
  refine ⟨n',hn',e/A,?_,?_⟩
  · rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr ha)).mpr
    exact he'.trans (by nlinarith only [hW, show 1 ≤ |A| from hA, mul_nonneg hW (sub_nonneg.mpr (show 1 ≤ |A| from hA))])
  · rw [hshift]
    change A*(m:ℝ)=6 at hmA
    change x+C*q/A=6*(-(m:ℝ)*v116Shift n ζ)+e/A
    field_simp [ha]
    dsimp [e]
    linear_combination (6*v116Shift n ζ)*hmA

/-- The actual graph's color words are selected by the previously
proved dense-neighborhood argument. The remaining edge-degree/cardinality
bridge is explicit, rather than hidden in a claim about the paper lemma. -/
theorem v118_actual_dense_paths {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hik : i ≠ k) (hjk : j ≠ k) (η : ℝ) (hη : 0 < η)
    (hedge : η*D.M^2 ≤ ∑ v, v40Degree (v40GraphMatrix
      (v117BlockGraph D Cres H S hS i j k hi hj hk hik hjk)) v) :
    ∃ A : Finset {u : ℝ // u ∈ D.labels i}, η*D.M/5 ≤ (A.card:ℝ) ∧
      ∀ u ∈ A, ∀ w ∈ A, η^5*D.M^3/(8*1600^2) ≤
        (((v40Walks (v117BlockGraph D Cres H S hS i j k hi hj hk hik hjk) u w).image
          (v40WalkColors (v117BlockGraph D Cres H S hS i j k hi hj hk hik hjk) u w)).card:ℝ) := by
  classical
  apply v40_dense_colored_paths _ D.M η (by linarith [H.M_ge]) hη
  · simpa using H.label_bound i hi
  · have h := H.label_bound j hj
    have h' : (Fintype.card {v : ℝ // v ∈ D.labels j}:ℝ) ≤ D.M := by simpa using h
    linarith [H.M_ge]
  · exact hedge

/-- Each actual four-color word yields a normalized difference witness
in the real horizontal neighborhood. This links the selected paths to
the packing lemma rather than treating colors as independent labels. -/
theorem v118_actual_word_residual {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k l : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (u w : {a : ℝ // a ∈ D.labels i}) (R : ℝ) (hR0 : 0 ≤ R)
    (hR : ∀ s ∈ S, D.radius s ≤ R)
    (c : ℝ × ℝ × ℝ × ℝ)
    (hc : c ∈ (v40Walks (v117BlockGraph D Cres H S hS i j k hi hj hk hik hjk) u w).image
      (v40WalkColors (v117BlockGraph D Cres H S hS i j k hi hj hk hik hjk) u w)) :
    u.val-w.val+((k.val:ℝ)-(l.val:ℝ))*(c.1-c.2.1+c.2.2.1-c.2.2.2)/
      ((i.val:ℝ)-(l.val:ℝ)) ∈ v118Neighborhood D.zeta (24*D.B) (4*D.ν*R) := by
  classical
  let G := v117BlockGraph D Cres H S hS i j k hi hj hk hik hjk
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
  have hw : G.adjacent u p.2.1 ∧ G.adjacent p.1 p.2.1 ∧
      G.adjacent p.1 p.2.2 ∧ G.adjacent w p.2.2 :=
    (Finset.mem_filter.mp (show p ∈ v40Walks G u w from hp)).2
  obtain ⟨n,hn,he⟩ := v117_actual_path_difference D Cres H S hS i j k l
    hi hj hk hij hik hjk hli hlj hlk u.val p.1.val w.val p.2.1.val p.2.2.val R hR
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  exact v118_normalize_difference i l (Ne.symm hli) D.zeta D.B (4*D.ν*R)
    (u.val-w.val) ((k.val:ℝ)-(l.val:ℝ))
    (G.color u p.2.1-G.color p.1 p.2.1+G.color p.1 p.2.2-G.color w p.2.2)
    (by linarith [H.B_ge]) (by have h := H.nu_ge; positivity) n hn he

end OpenAI086
