import OpenAI086.Compat
import OpenAI086.Section09_SparseCounting.ProgressionData
import OpenAI086.PaperProofs.PaperSparseColoredWalks
import OpenAI086.Versioned.PaperV54GreedyBlocks

/-! V117: construct the colored graph used on pp.82–83 of Lemma 9.1
from actual progression tuples.  Derive its properness from pair
uniqueness, then extract the four-edge annular identity.  The global
difference-cover and slab argument remain open. Source candidates only. -/
namespace OpenAI086

variable {gap : ℝ}

/-- An edge is an actual occurrence in the selected counting block. -/
def v117BlockEdge {d : ℕ} (D : V116ProgressionData d) (S : Finset ℤ)
    (i j : V116Role) (u v : ℝ) : Prop :=
  ∃ s ∈ S, ∃ a ∈ D.tuples s, a i = u ∧ a j = v

/-- Choose one occurrence for an edge. Its color is the actual third label. -/
noncomputable def v117EdgeColor {d : ℕ} (D : V116ProgressionData d)
    (S : Finset ℤ) (i j k : V116Role) (u v : ℝ) : ℝ := by
  classical
  exact if h : v117BlockEdge D S i j u v then
    (Classical.choose (Classical.choose_spec h).2) k else 0

/-- The chosen color and both endpoints occur in a single actual tuple. -/
theorem v117_edge_color_spec {d : ℕ} (D : V116ProgressionData d)
    (S : Finset ℤ) (i j k : V116Role) (u v : ℝ)
    (h : v117BlockEdge D S i j u v) :
    ∃ s ∈ S, ∃ a ∈ D.tuples s,
      a i = u ∧ a j = v ∧ a k = v117EdgeColor D S i j k u v := by
  classical
  have hs := Classical.choose_spec h
  have ha := Classical.choose_spec hs.2
  refine ⟨Classical.choose h, hs.1, Classical.choose hs.2, ha.1,
    ha.2.1, ha.2.2, ?_⟩
  simp [v117EdgeColor, h]

/-- Color is independent of which scale/tuple witnessed the edge. -/
theorem v117_edge_color_agrees {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (s : ℤ) (hs : s ∈ S) (a : V116Tuple) (ha : a ∈ D.tuples s) :
    v117EdgeColor D S i j k (a i) (a j) = a k := by
  obtain ⟨t,ht,b,hb,hu,hv,hc⟩ := v117_edge_color_spec D S i j k (a i) (a j)
    ⟨s,hs,a,ha,rfl,rfl⟩
  have hab := H.pair_unique i hi j hj hij t (hS ht) s (hS hs) b hb a ha hu hv
  rw [← hc, hab]

/-- Proper coloring on finite vertex sets of actual labels.  No coloring
or injectivity hypothesis is supplied separately. -/
noncomputable def v117BlockGraph {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hik : i ≠ k) (hjk : j ≠ k) :
    BipartiteProperColoring {u : ℝ // u ∈ D.labels i}
      {v : ℝ // v ∈ D.labels j} ℝ where
  adjacent u v := v117BlockEdge D S i j u.val v.val
  color u v := v117EdgeColor D S i j k u.val v.val
  left_unique := by
    intro u v w hv hw hc
    obtain ⟨s,hs,a,ha,hai,haj,hak⟩ := v117_edge_color_spec D S i j k u.val v.val hv
    obtain ⟨t,ht,b,hb,hbi,hbj,hbk⟩ := v117_edge_color_spec D S i j k u.val w.val hw
    have hab := H.pair_unique i hi k hk hik s (hS hs) t (hS ht) a ha b hb
      (hai.trans hbi.symm) (hak.trans (hc.trans hbk.symm))
    apply Subtype.ext
    exact haj.symm.trans ((congrArg (fun x : V116Tuple => x j) hab).trans hbj)
  right_unique := by
    intro v u w hu hw hc
    obtain ⟨s,hs,a,ha,hai,haj,hak⟩ := v117_edge_color_spec D S i j k u.val v.val hu
    obtain ⟨t,ht,b,hb,hbi,hbj,hbk⟩ := v117_edge_color_spec D S i j k w.val v.val hw
    have hab := H.pair_unique j hj k hk hjk s (hS hs) t (hS ht) a ha b hb
      (haj.trans hbj.symm) (hak.trans (hc.trans hbk.symm))
    apply Subtype.ext
    exact hai.symm.trans ((congrArg (fun x : V116Tuple => x i) hab).trans hbi)

/-- Every used edge color belongs to the actual third-role label set. -/
theorem v117_edge_color_mem {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k : V116Role) (hk : k ∈ D.core)
    (u v : ℝ) (h : v117BlockEdge D S i j u v) :
    v117EdgeColor D S i j k u v ∈ D.labels k := by
  obtain ⟨s,hs,a,ha,_,_,hc⟩ := v117_edge_color_spec D S i j k u v h
  rw [← hc]
  exact (H.tuple_labels s (hS hs) a ha).1 k hk

/-- Extract the annular witness for an actual edge, using the three
chosen roles in the paper. -/
theorem v117_edge_annular {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k l : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (u v : ℝ) (h : v117BlockEdge D S i j u v) :
    ∃ s ∈ S, ∃ n : Fin d → ℤ, v116ShiftBound n D.B ∧
      D.μ * D.radius s ≤
        |((i.val:ℝ)-(l.val:ℝ))*u + ((j.val:ℝ)-(l.val:ℝ))*v +
        ((k.val:ℝ)-(l.val:ℝ))*v117EdgeColor D S i j k u v + 36*v116Shift n D.zeta| ∧
      |((i.val:ℝ)-(l.val:ℝ))*u + ((j.val:ℝ)-(l.val:ℝ))*v +
        ((k.val:ℝ)-(l.val:ℝ))*v117EdgeColor D S i j k u v + 36*v116Shift n D.zeta| ≤
        D.ν * D.radius s := by
  classical
  obtain ⟨s,hs,a,ha,hu,hv,hc⟩ := v117_edge_color_spec D S i j k u v h
  have hsub : ({i,j,k} : Finset V116Role) ⊆ D.core := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({i,j,k} : Finset V116Role).card = 3 := by
    simp [hij,hik,hjk]
  have hnot : l ∉ ({i,j,k} : Finset V116Role) := by simp [hli,hlj,hlk]
  obtain ⟨n,hn,hlo,hup⟩ := H.annular s (hS hs) a ha {i,j,k} hsub hcard l hnot
  have he : (∑ r ∈ ({i,j,k} : Finset V116Role), ((r.val:ℝ)-(l.val:ℝ))*a r) =
      ((i.val:ℝ)-(l.val:ℝ))*u + ((j.val:ℝ)-(l.val:ℝ))*v +
        ((k.val:ℝ)-(l.val:ℝ))*v117EdgeColor D S i j k u v := by
    simp [Finset.sum_insert, hij, hik, hjk, hu, hv, hc]
    <;> ring
  rw [he] at hlo hup
  exact ⟨s,hs,n,hn,hlo,hup⟩

/-- Alternating sum of the four annular tests cancels the two middle
vertices and the two labels in the opposite role. -/
theorem v117_four_edge_identity (A B C u w z v t c1 c2 c3 c4
    sh1 sh2 sh3 sh4 e1 e2 e3 e4 : ℝ)
    (h1 : A*u+B*v+C*c1+36*sh1=e1)
    (h2 : A*z+B*v+C*c2+36*sh2=e2)
    (h3 : A*z+B*t+C*c3+36*sh3=e3)
    (h4 : A*w+B*t+C*c4+36*sh4=e4) :
    A*(u-w)+C*(c1-c2+c3-c4)+36*(sh1-sh2+sh3-sh4)=e1-e2+e3-e4 := by
  linear_combination h1-h2+h3-h4

/-- Four horizontal shifts combine with no dependence on their real
frequencies. -/
theorem v117_four_shift {d : ℕ} (n1 n2 n3 n4 : Fin d → ℤ) (ζ : Fin d → ℝ) :
    v116Shift (fun i => n1 i-n2 i+n3 i-n4 i) ζ =
    v116Shift n1 ζ-v116Shift n2 ζ+v116Shift n3 ζ-v116Shift n4 ζ := by
  simp only [v116Shift, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Shift reserve used in the difference neighborhood. -/
theorem v117_four_shift_bound {d : ℕ} (n1 n2 n3 n4 : Fin d → ℤ) (B : ℝ)
    (h1 : v116ShiftBound n1 B) (h2 : v116ShiftBound n2 B)
    (h3 : v116ShiftBound n3 B) (h4 : v116ShiftBound n4 B) :
    v116ShiftBound (fun i => n1 i-n2 i+n3 i-n4 i) (4*B) := by
  intro i
  simp only [Int.cast_sub, Int.cast_add]
  have h12 := v24_abs_sub_le (n1 i:ℝ) (n2 i:ℝ)
  have h123 := abs_add_le ((n1 i:ℝ)-(n2 i:ℝ)) (n3 i:ℝ)
  have h1234 := v24_abs_sub_le ((n1 i:ℝ)-(n2 i:ℝ)+(n3 i:ℝ)) (n4 i:ℝ)
  linarith [h1 i,h2 i,h3 i,h4 i]

/-- Two occurrences with identical ordered four colors have close
differences modulo their horizontal shift errors. This is the algebraic
basis of the packing argument, before the maximal packing is constructed. -/
theorem v117_same_color_difference (A C q x y sx sy ex ey W : ℝ)
    (hx : A*x+C*q+36*sx=ex) (hy : A*y+C*q+36*sy=ey)
    (hex : |ex| ≤ W) (hey : |ey| ≤ W) :
    |A*(x-y)+36*(sx-sy)| ≤ 2*W := by
  rw [show A*(x-y)+36*(sx-sy)=ex-ey by linear_combination hx-hy]
  linarith [v24_abs_sub_le ex ey]


/-- The simple graph's edge set, as a finite set of pairs of actual
labels, with duplicate scale occurrences removed. -/
noncomputable def v117BlockPairs {d : ℕ} (D : V116ProgressionData d)
    (S : Finset ℤ) (i j : V116Role) : Finset (ℝ × ℝ) := by
  classical
  exact ((D.labels i).product (D.labels j)).filter
    (fun p => v117BlockEdge D S i j p.1 p.2)

/-- Every pair from a scale in the block belongs to the simple graph. -/
theorem v117_scale_pairs_subset {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (s : ℤ) (hs : s ∈ S) :
    v116PairSet D i j s ⊆ v117BlockPairs D S i j := by
  classical
  intro p hp
  have hl := v116_pair_subset D Cres H i j hi hj s (hS hs) hp
  apply Finset.mem_filter.mpr
  refine ⟨hl, ?_⟩
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp
    (show p ∈ (D.tuples s).image (fun a => (a i,a j)) from hp)
  exact ⟨s,hs,a,ha,congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- At most L scale occurrences per simple edge. This supplies the
edge-density input to the many-four-step-path argument on p.83. -/
theorem v117_block_mass_le_edges {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) :
    (∑ s ∈ S, (D.count s:ℝ)) ≤ D.L*((v117BlockPairs D S i j).card:ℝ) := by
  classical
  let P := v117BlockPairs D S i j
  have he (s : ℤ) (hs : s ∈ S) : (D.count s:ℝ) =
      ∑ p ∈ P, if p ∈ v116PairSet D i j s then (1:ℝ) else 0 := by
    rw [← v116_pair_card D Cres H i j hi hj hij s (hS hs), ← Finset.sum_filter]
    have hf : P.filter (fun p => p ∈ v116PairSet D i j s) = v116PairSet D i j s := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨v117_scale_pairs_subset D Cres H S hS i j hi hj s hs h,h⟩⟩
    rw [hf]
    simp
  have hocc (p : ℝ × ℝ) :
      (∑ s ∈ S, if p ∈ v116PairSet D i j s then (1:ℝ) else 0) ≤ D.L := by
    calc
      _ ≤ ∑ s ∈ D.scales, if p ∈ v116PairSet D i j s then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hS
        intro s _ _
        split_ifs <;> norm_num
      _ ≤ D.L := by
        rw [← Finset.sum_filter]
        rcases p with ⟨a,b⟩
        simpa [v116PairOccurrences] using H.pair_occurs i hi j hj hij a b
  calc
    _ = ∑ s ∈ S, ∑ p ∈ P, if p ∈ v116PairSet D i j s then (1:ℝ) else 0 :=
      Finset.sum_congr rfl he
    _ = ∑ p ∈ P, ∑ s ∈ S, if p ∈ v116PairSet D i j s then (1:ℝ) else 0 := by rw [Finset.sum_comm]
    _ ≤ ∑ _p ∈ P, D.L := Finset.sum_le_sum (fun p _ => hocc p)
    _ = _ := by simp [P,nsmul_eq_mul,mul_comm]

/-- If the block mass exceeds κ M², at least (κ/L)M² distinct edges
are present. No graph-density assumption has to be supplied. -/
theorem v117_block_density {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) (κ : ℝ)
    (hm : κ*D.M^2 ≤ ∑ s ∈ S, (D.count s:ℝ)) :
    (κ/D.L)*D.M^2 ≤ ((v117BlockPairs D S i j).card:ℝ) := by
  have hL : 0 < D.L := by linarith [H.L_ge]
  have h := hm.trans (v117_block_mass_le_edges D Cres H S hS i j hi hj hij)
  have hh : κ*D.M^2 / D.L ≤ ((v117BlockPairs D S i j).card:ℝ) :=
    (div_le_iff₀ hL).mpr (by simpa [mul_comm] using h)
  simpa [div_mul_eq_mul_div] using hh

/-- Actual four-edge path: extract the four witnesses, combine their
integer shifts, and obtain the required uniform difference error.
The endpoints and both intermediate vertices are real labels. -/
theorem v117_actual_path_difference {d : ℕ} (D : V116ProgressionData d)
    (Cres : ℝ) (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ)
    (hS : S ⊆ D.scales) (i j k l : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k)
    (u z w v t R : ℝ) (hR : ∀ s ∈ S, D.radius s ≤ R)
    (h1 : v117BlockEdge D S i j u v) (h2 : v117BlockEdge D S i j z v)
    (h3 : v117BlockEdge D S i j z t) (h4 : v117BlockEdge D S i j w t) :
    ∃ n : Fin d → ℤ, v116ShiftBound n (4*D.B) ∧
      |((i.val:ℝ)-(l.val:ℝ))*(u-w) + ((k.val:ℝ)-(l.val:ℝ))*
        (v117EdgeColor D S i j k u v-v117EdgeColor D S i j k z v+
         v117EdgeColor D S i j k z t-v117EdgeColor D S i j k w t) +
        36*v116Shift n D.zeta| ≤ 4*D.ν*R := by
  obtain ⟨s1,hs1,n1,hn1,hlo1,hup1⟩ :=
    v117_edge_annular D Cres H S hS i j k l hi hj hk hij hik hjk hli hlj hlk u v h1
  obtain ⟨s2,hs2,n2,hn2,hlo2,hup2⟩ :=
    v117_edge_annular D Cres H S hS i j k l hi hj hk hij hik hjk hli hlj hlk z v h2
  obtain ⟨s3,hs3,n3,hn3,hlo3,hup3⟩ :=
    v117_edge_annular D Cres H S hS i j k l hi hj hk hij hik hjk hli hlj hlk z t h3
  obtain ⟨s4,hs4,n4,hn4,hlo4,hup4⟩ :=
    v117_edge_annular D Cres H S hS i j k l hi hj hk hij hik hjk hli hlj hlk w t h4
  have hν : 0 ≤ D.ν := by linarith [H.nu_ge]
  have hr (s : ℤ) : 0 ≤ D.μ*D.radius s := by
    unfold V116ProgressionData.radius
    have hp := H.radius_pos
    have hm := H.mu_pos
    positivity
  have hu1 := hup1.trans (mul_le_mul_of_nonneg_left (hR s1 hs1) hν)
  have hu2 := hup2.trans (mul_le_mul_of_nonneg_left (hR s2 hs2) hν)
  have hu3 := hup3.trans (mul_le_mul_of_nonneg_left (hR s3 hs3) hν)
  have hu4 := hup4.trans (mul_le_mul_of_nonneg_left (hR s4 hs4) hν)
  have hl1 := abs_le.mp hu1
  have hl2 := abs_le.mp hu2
  have hl3 := abs_le.mp hu3
  have hl4 := abs_le.mp hu4
  have hnonneg : 0 ≤ D.ν*R := (abs_nonneg _).trans hu1
  refine ⟨fun a => n1 a-n2 a+n3 a-n4 a,
    v117_four_shift_bound n1 n2 n3 n4 D.B hn1 hn2 hn3 hn4, ?_⟩
  rw [v117_four_shift]
  apply abs_le.mpr
  constructor <;> nlinarith only [hl1.1,hl1.2,hl2.1,hl2.2,hl3.1,hl3.2,hl4.1,hl4.2,hnonneg]

/-- Dividing the four-edge relation by the nonzero role coefficient
preserves the paper's integer shift lattice: 36/A = 6*(6/A). -/
theorem v117_role_divisor (i l : V116Role) (h : i ≠ l) :
    ∃ m : ℤ, |m| ≤ 6 ∧
      ((i.val:ℝ)-(l.val:ℝ))*(m:ℝ)=6 ∧ 1 ≤ |(i.val:ℝ)-(l.val:ℝ)| := by
  fin_cases i <;> fin_cases l <;>
    first | exact (h rfl).elim
          | exact ⟨6, by norm_num, by norm_num, by norm_num⟩
          | exact ⟨-6, by norm_num, by norm_num, by norm_num⟩
          | exact ⟨3, by norm_num, by norm_num, by norm_num⟩
          | exact ⟨-3, by norm_num, by norm_num, by norm_num⟩
          | exact ⟨2, by norm_num, by norm_num, by norm_num⟩
          | exact ⟨-2, by norm_num, by norm_num, by norm_num⟩

end OpenAI086
