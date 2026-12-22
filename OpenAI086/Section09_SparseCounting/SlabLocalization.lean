import OpenAI086.Compat
import OpenAI086.Section09_SparseCounting.GlobalOccurrences
import OpenAI086.Section09_SparseCounting.SlabIntegration

/-! Quantitative local third-coordinate localization for the slab on
p.86. The witnesses are extracted from finite integer neighborhoods.
The integer 6 reserve is used before division by a role coefficient. -/
namespace OpenAI086

/-- Recover the actual horizontal and scalar witnesses from a finite
neighborhood membership, including possible noninjective lattice images. -/
theorem v151_paperU_elim {d : ℕ} (ζ : Fin d → ℝ) (h : ℝ) (N K t : ℤ)
    (x : ℝ) (hx : x ∈ v127PaperU ζ h N K t) :
    ∃ (n : Fin d → ℤ) (k : ℤ), (∀ j, |n j| ≤ t*N) ∧ |k| ≤ t*K ∧
      x = 6*v116Shift n ζ+h*(k:ℝ) := by
  classical
  unfold v127PaperU v127U at hx
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hx
  have hb := (v127_mem_box _ _ _).mp hz
  refine ⟨fun j => z j.succ,z 0,?_,?_,?_⟩
  · intro j
    simpa using hb j.succ
  · simpa using hb 0
  · rw [← he]
    simp [v127Linear,Fin.sum_univ_succ,v116Shift,Finset.mul_sum] <;> ring

/-- A scalar linear combination of two reserved horizontal shifts and
an annular shift is still an integer horizontal shift. -/
theorem v151_shift_linear {d : ℕ} (ζ : Fin d → ℝ) (a b c : ℤ)
    (n m p : Fin d → ℤ) :
    v116Shift (fun j => a*n j+b*m j+c*p j) ζ =
      (a:ℝ)*v116Shift n ζ+(b:ℝ)*v116Shift m ζ+(c:ℝ)*v116Shift p ζ := by
  simp only [v116Shift,Int.cast_add,Int.cast_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  ring

theorem v151_shift_bound_linear {d : ℕ} (a b c : ℤ) (n m p : Fin d → ℤ)
    (A B C : ℝ) (hn : v116ShiftBound n A) (hm : v116ShiftBound m B)
    (hp : v116ShiftBound p C) :
    v116ShiftBound (fun j => a*n j+b*m j+c*p j) (|(a:ℝ)|*A+|(b:ℝ)|*B+|(c:ℝ)|*C) := by
  intro j
  push_cast
  calc
    _ ≤ |(a:ℝ)*(n j:ℝ)+(b:ℝ)*(m j:ℝ)|+|(c:ℝ)*(p j:ℝ)| := abs_add_le _ _
    _ ≤ (|(a:ℝ)*(n j:ℝ)|+|(b:ℝ)*(m j:ℝ)|)+|(c:ℝ)*(p j:ℝ)| := add_le_add_left (abs_add_le _ _) _
    _ = |(a:ℝ)|*|(n j:ℝ)|+|(b:ℝ)|*|(m j:ℝ)|+|(c:ℝ)|*|(p j:ℝ)| := by simp only [abs_mul]
    _ ≤ _ := by
      gcongr
      · exact hn j
      · exact hm j
      · exact hp j

/-- Each nonzero progression coefficient divides 6 in the integers,
with quotient of magnitude at most six. -/
theorem v151_role_divides_six (a : ℤ) (ha : a ≠ 0) (hb : |a| ≤ 3) :
    ∃ t : ℤ, t*a=6 ∧ |t| ≤ 6 := by
  have h := abs_le.mp hb
  interval_cases a <;> first | contradiction | exact ⟨-2,by decide,by decide⟩ |
    exact ⟨-3,by decide,by decide⟩ | exact ⟨-6,by decide,by decide⟩ |
    exact ⟨6,by decide,by decide⟩ | exact ⟨3,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩

/-- Actual local slab coordinate identity. The two first-coordinate
boxes are represented by their horizontal and scalar witnesses.
No real-valued horizontal coefficient is introduced by division. -/
theorem v151_localize_third {d : ℕ} (ζ : Fin d → ℝ) (a b c : ℤ)
    (hc : c ≠ 0) (hc3 : |c| ≤ 3) (x y z A B u v e : ℝ)
    (n m p : Fin d → ℤ)
    (hx : x=A+6*v116Shift n ζ+u)
    (hy : y=B+6*v116Shift m ζ+v)
    (he : (a:ℝ)*x+(b:ℝ)*y+(c:ℝ)*z+36*v116Shift p ζ=e) :
    ∃ q : Fin d → ℤ, ∃ err : ℝ,
      z=-((a:ℝ)*A+(b:ℝ)*B)/(c:ℝ)+v116Shift q ζ+err ∧
      q = (fun j => -(Classical.choose (v151_role_divides_six c hc hc3)) *
        (a*n j+b*m j+6*p j)) ∧
      err=(e-(a:ℝ)*u-(b:ℝ)*v)/(c:ℝ) := by
  classical
  let t := Classical.choose (v151_role_divides_six c hc hc3)
  have ht := (Classical.choose_spec (v151_role_divides_six c hc hc3)).1
  have ht' : (t:ℝ)*(c:ℝ)=6 := by exact_mod_cast ht
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  let q : Fin d → ℤ := fun j => -t*(a*n j+b*m j+6*p j)
  have hq : v116Shift q ζ = -(t:ℝ)*((a:ℝ)*v116Shift n ζ+(b:ℝ)*v116Shift m ζ+6*v116Shift p ζ) := by
    unfold q v116Shift
    push_cast
    simp only [Finset.mul_sum,Finset.sum_add_distrib,add_mul]
    ring
  refine ⟨q,(e-(a:ℝ)*u-(b:ℝ)*v)/(c:ℝ),?_,rfl,rfl⟩
  rw [hq]
  rw [hx,hy] at he
  have htc := congrArg (fun r : ℝ => r*((a:ℝ)*v116Shift n ζ+(b:ℝ)*v116Shift m ζ+6*v116Shift p ζ)) ht'
  field_simp [hc']
  nlinarith only [he,htc]

/-- A convenient explicit reserve for the third-coordinate error. It
uses only |c| ≥ 1, not the magnitude of the unrestricted frequencies. -/
theorem v151_third_error_bound (a b c : ℤ) (hc : c ≠ 0)
    (u v e U V W : ℝ) (hu : |u| ≤ U) (hv : |v| ≤ V) (he : |e| ≤ W) :
    |(e-(a:ℝ)*u-(b:ℝ)*v)/(c:ℝ)| ≤ W+|(a:ℝ)|*U+|(b:ℝ)|*V := by
  have hc1 : (1:ℝ) ≤ |(c:ℝ)| := by
    have h : (1:ℤ) ≤ |c| := by omega
    exact_mod_cast h
  have hnum : |e-(a:ℝ)*u-(b:ℝ)*v| ≤ W+|(a:ℝ)|*U+|(b:ℝ)|*V := by
    calc
      _ ≤ |e-(a:ℝ)*u|+|(b:ℝ)*v| := v24_abs_sub_le _ _
      _ ≤ (|e|+|(a:ℝ)*u|)+|(b:ℝ)*v| := add_le_add_left (v24_abs_sub_le _ _) _
      _ = |e|+|(a:ℝ)|*|u|+|(b:ℝ)|*|v| := by rw [abs_mul,abs_mul]
      _ ≤ _ := by gcongr
  rw [abs_div]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hc1)).mpr
  exact hnum.trans (by nlinarith only [hc1,show 0 ≤ W+|(a:ℝ)|*U+|(b:ℝ)|*V from
    le_trans (abs_nonneg _) hnum])

/-- Quantitative local fiber theorem on the actual finite box witnesses.
The horizontal width is 18 N1 + 18 N2 + 36 B, and the scalar width
is W + 3 U1 + 3 U2.  Both are independent of zeta. -/
theorem v151_localize_third_bounded {d : ℕ} (ζ : Fin d → ℝ) (a b c : ℤ)
    (ha3 : |a| ≤ 3) (hb3 : |b| ≤ 3) (hc : c ≠ 0) (hc3 : |c| ≤ 3)
    (x y z A B u v e N1 N2 N3 U1 U2 W : ℝ) (n m p : Fin d → ℤ)
    (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2) (hN3 : 0 ≤ N3)
    (hn : v116ShiftBound n N1) (hm : v116ShiftBound m N2) (hp : v116ShiftBound p N3)
    (hu : |u| ≤ U1) (hv : |v| ≤ U2) (heW : |e| ≤ W)
    (hx : x=A+6*v116Shift n ζ+u) (hy : y=B+6*v116Shift m ζ+v)
    (he : (a:ℝ)*x+(b:ℝ)*y+(c:ℝ)*z+36*v116Shift p ζ=e) :
    ∃ q : Fin d → ℤ, ∃ err : ℝ,
      z=-((a:ℝ)*A+(b:ℝ)*B)/(c:ℝ)+v116Shift q ζ+err ∧
      v116ShiftBound q (18*N1+18*N2+36*N3) ∧ |err| ≤ W+3*U1+3*U2 := by
  classical
  obtain ⟨q,err,hz,hq,herr⟩ := v151_localize_third ζ a b c hc hc3 x y z A B u v e n m p hx hy he
  let t := Classical.choose (v151_role_divides_six c hc hc3)
  have ht : |(t:ℝ)| ≤ 6 := by
    exact_mod_cast (Classical.choose_spec (v151_role_divides_six c hc hc3)).2
  have ha : |(a:ℝ)| ≤ 3 := by exact_mod_cast ha3
  have hb : |(b:ℝ)| ≤ 3 := by exact_mod_cast hb3
  have hU : 0 ≤ U1 := (abs_nonneg _).trans hu
  have hV : 0 ≤ U2 := (abs_nonneg _).trans hv
  refine ⟨q,err,hz,?_,?_⟩
  · intro j
    rw [hq]
    push_cast
    rw [abs_mul,abs_neg]
    have hlin := v151_shift_bound_linear a b 6 n m p N1 N2 N3 hn hm hp j
    push_cast at hlin
    norm_num at hlin
    have hlin' : |(a:ℝ)*(n j:ℝ)+(b:ℝ)*(m j:ℝ)+6*(p j:ℝ)| ≤ 3*N1+3*N2+6*N3 := by
      exact hlin.trans (by gcongr)
    change |(t:ℝ)|*|(a:ℝ)*(n j:ℝ)+(b:ℝ)*(m j:ℝ)+6*(p j:ℝ)| ≤ _
    calc
      _ ≤ 6*(3*N1+3*N2+6*N3) := mul_le_mul ht hlin' (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [herr]
    exact (v151_third_error_bound a b c hc u v e U1 U2 W hu hv heW).trans (by gcongr)

/-- Differences of localized third-coordinate values have no dependence
on the center of the local fiber. A distinct-anchor collision is
excluded when the explicitly accumulated reserve fits Q and Sigma. -/
theorem v151_anchor_collision {d : ℕ} (D : V116ProgressionData d) (Cres gap : ℝ)
    (H : V116SparseHypotheses D Cres gap) (i : V116Role) (hi : i ∈ D.core)
    (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (a b : V116Tuple) (ha : a ∈ D.tuples s) (hb : b ∈ D.tuples t) (hne : a i ≠ b i)
    (p q center u v w : ℝ) (n m k : Fin d → ℤ)
    (hp : p=center+v116Shift n D.zeta+u)
    (hq : q=center+v116Shift m D.zeta+v)
    (hcoll : a i+p-(b i+q)=v116Shift k D.zeta+w)
    (N E : ℝ) (hn : v116ShiftBound n N) (hm : v116ShiftBound m N)
    (hk : v116ShiftBound k N) (hu : |u| ≤ E) (hv : |v| ≤ E) (hw : |w| ≤ E)
    (hQ : 3*N ≤ D.Q) (hSig : 3*E ≤ D.Sig*max (D.radius s) (D.radius t)) : False := by
  let j : Fin d → ℤ := fun r => n r-m r-k r
  have hj : v116ShiftBound j D.Q := by
    intro r
    have h0 : |(j r:ℝ)| ≤ 3*N := by
      dsimp [j]
      push_cast
      linarith only [v24_abs_sub_le (n r:ℝ) (m r:ℝ),v24_abs_sub_le ((n r:ℝ)-(m r:ℝ)) (k r:ℝ),hn r,hm r,hk r]
    exact h0.trans hQ
  have hj' : v116Shift j D.zeta=v116Shift n D.zeta-v116Shift m D.zeta-v116Shift k D.zeta := by
    simp only [j,v116Shift,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  have heq : a i-b i+v116Shift j D.zeta=w-u+v := by rw [hj']; linarith only [hp,hq,hcoll]
  have he : |w-u+v| ≤ 3*E := by linarith only [v24_abs_sub_le w u,abs_add_le (w-u) v,hu,hv,hw]
  have hsep := H.separated i hi s hs t ht a ha b hb hne j hj
  rw [heq] at hsep
  exact (not_lt_of_ge (he.trans hSig)) hsep

end OpenAI086
