import OpenAI086.Section09_SparseCounting.FiniteNeighborhoods

/-! V128: extract actual covers from finite additive growth, including the
anchor amplification that eliminates the third label-cardinality factor.
The localization of each slab fiber into its horizontal box is separate. -/
namespace OpenAI086

/-- One anchor piece contains at least |X|/|A| points. No disjointness
of the anchor translates is needed for this pigeonhole argument. -/
theorem v128_anchor_piece (A U X : Finset ℝ) (hX : X.Nonempty)
    (hcover : X ⊆ v120Sumset A U) :
    ∃ a ∈ A, ∃ Y : Finset ℝ, Y ⊆ X ∧ Y ⊆ v120Translate U a ∧
      (X.card:ℝ) ≤ (A.card:ℝ)*(Y.card:ℝ) := by
  classical
  let Y := fun a : ℝ => X.filter (fun x => x-a ∈ U)
  have hc (x : ℝ) (hx : x ∈ X) : ∃ a ∈ A, x ∈ Y a := by
    obtain ⟨a,ha,u,hu,he⟩ := (v120_mem_sumset A U x).mp (hcover hx)
    exact ⟨a,ha,Finset.mem_filter.mpr ⟨hx,by rw [show x-a=u by linarith]; exact hu⟩⟩
  have hAn : A.Nonempty := by
    obtain ⟨x,hx⟩ := hX
    obtain ⟨a,ha,_⟩ := hc x hx
    exact ⟨a,ha⟩
  have hsum : (X.card:ℝ) ≤ ∑ a ∈ A, ((Y a).card:ℝ) := by
    calc
      _ = ∑ _x ∈ X, (1:ℝ) := by simp
      _ ≤ ∑ x ∈ X, ∑ a ∈ A, if x ∈ Y a then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨a,ha,hxa⟩ := hc x hx
        have h := Finset.single_le_sum (f := fun b => if x ∈ Y b then (1:ℝ) else 0)
          (fun b _ => by split_ifs <;> norm_num) ha
        simpa [hxa] using h
      _ = ∑ a ∈ A, ∑ x ∈ X, if x ∈ Y a then (1:ℝ) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_filter]
        have he : X.filter (fun x => x ∈ Y a) = Y a := by
          ext x
          simp [Y]
        simp [he]
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image A (fun a => ((Y a).card:ℝ)) hAn
  refine ⟨a,ha,Y a,Finset.filter_subset _ _,?_,?_⟩
  · intro x hx
    have hu := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨x-a,hu,by ring⟩
  · exact hsum.trans (by
      calc
        _ ≤ ∑ _b ∈ A, ((Y a).card:ℝ) := Finset.sum_le_sum hmax
        _ = _ := by simp)

/-- If Y lies in an anchor neighborhood and P is separated by its
 difference neighborhood, the translates Y-p for p∈P are disjoint.
The resulting packing count is derived from actual finite sets. -/
theorem v128_growth_packing (X Y B P U : Finset ℝ) (m : ℕ) (r : ℝ)
    (hY : Y ⊆ X) (hP : P ⊆ v120IterSum B m)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p-q ∉ U)
    (hYdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ U)
    (hgrowth : ((v120Sumset X ((v120IterSum B m).image Neg.neg)).card:ℝ) ≤ r^m*(X.card:ℝ)) :
    (P.card:ℝ)*(Y.card:ℝ) ≤ r^m*(X.card:ℝ) := by
  classical
  let W := fun p : ℝ => v120Translate Y (-p)
  have hsub : ∀ p ∈ P, W p ⊆ v120Sumset X ((v120IterSum B m).image Neg.neg) := by
    intro p hp x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (v120_mem_sumset _ _ _).mpr ⟨y,hY hy,-p,Finset.mem_image.mpr ⟨p,hP hp,rfl⟩,rfl⟩
  have hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (W p) (W q) := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hyY,he⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hzY,hf⟩ := Finset.mem_image.mp hy
    apply hsep p hp q hq hpq
    rw [show p-q=y-z by linarith]
    exact hYdiff y hyY z hzY
  have hh := v118_disjoint_witness_budget P _ W hsub hd
  have hs : (∑ p ∈ P, ((W p).card:ℝ)) = (P.card:ℝ)*(Y.card:ℝ) := by
    simp [W,v120_translate_card]
  rw [hs] at hh
  exact hh.trans hgrowth

/-- A maximal packing yields the actual sumset cover with the paper's
single factor M, provided the minimal-growth estimate has been supplied.
Unlike an assumed cover, its centers are constructed by finite induction. -/
theorem v128_sumset_cover (X Y B U : Finset ℝ) (m : ℕ) (r M : ℝ)
    (hX : X.Nonempty) (hM : 0 < M) (hY : Y ⊆ X)
    (hsize : (X.card:ℝ) ≤ M*(Y.card:ℝ))
    (hzero : (0:ℝ) ∈ U) (hsym : ∀ x ∈ U, -x ∈ U)
    (hYdiff : ∀ y ∈ Y, ∀ z ∈ Y, y-z ∈ U)
    (hgrowth : ((v120Sumset X ((v120IterSum B m).image Neg.neg)).card:ℝ) ≤ r^m*(X.card:ℝ))
    (hr : 0 ≤ r) :
    ∃ P : Finset ℝ, P ⊆ v120IterSum B m ∧ (P.card:ℝ) ≤ r^m*M ∧
      v120IterSum B m ⊆ v120Sumset P U := by
  classical
  obtain ⟨P,hP,hsep,hcover⟩ := v118_finite_packing (v120IterSum B m)
    (fun p q => p-q ∈ U) (fun p => by simpa using hzero)
    (fun p q h => by rw [show q-p= -(p-q) by ring]; exact hsym _ h)
  have hp := v128_growth_packing X Y B P U m r hY hP hsep hYdiff hgrowth
  have hYpos : 0 < (Y.card:ℝ) := by
    have hXpos : 0 < (X.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos hM.le hn
    linarith
  have hbound : (P.card:ℝ) ≤ r^m*M := by
    apply (mul_le_mul_right hYpos).mp
    calc
      _ ≤ r^m*(X.card:ℝ) := hp
      _ ≤ r^m*(M*(Y.card:ℝ)) := mul_le_mul_of_nonneg_left hsize (pow_nonneg hr _)
      _ = _ := by ring
  refine ⟨P,hP,hbound,?_⟩
  intro x hx
  obtain ⟨p,hp,hxp⟩ := hcover x hx
  exact (v120_mem_sumset P U x).mpr ⟨p,hp,x-p,hxp,by ring⟩

/-- The local third-coordinate packing costs only r³ L/ρ rather than
r³ M. It uses the actual anchor product injection into a global packing. -/
theorem v128_local_third_bound (A P G : Finset ℝ) (r L ρ M c : ℝ)
    (hc : 0 < c) (hρ : 0 < ρ) (hL : 0 < L) (hM : 0 < M) (hr : 0 ≤ r)
    (hA : c*ρ*M/L ≤ (A.card:ℝ))
    (hG : (G.card:ℝ) ≤ r^3*M) (hprod : A.card*P.card ≤ G.card) :
    (P.card:ℝ) ≤ r^3*L/(c*ρ) := by
  have hp : (A.card:ℝ)*(P.card:ℝ) ≤ (G.card:ℝ) := by exact_mod_cast hprod
  have hh := (mul_le_mul_of_nonneg_right hA (show 0 ≤ (P.card:ℝ) by positivity)).trans (hp.trans hG)
  have hfac : 0 < c*ρ*M/L := by positivity
  apply (le_div_iff₀ (show 0 < c*ρ by positivity)).mpr
  have hmul := (le_div_iff₀ hL).mp (show (c*ρ*M)*(P.card:ℝ)/L ≤ r^3*M by simpa [div_mul_eq_mul_div] using hh)
  apply (mul_le_mul_right hM).mp
  nlinarith only [hmul]

end OpenAI086
