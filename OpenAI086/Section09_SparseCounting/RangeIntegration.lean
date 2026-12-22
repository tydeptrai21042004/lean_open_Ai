import OpenAI086.Section09_SparseCounting.GridTransport

/-! Additional actual range and side accounting, and a same-translator
separation lemma. The chronological thinning and large scale-gap
construction are still open. -/
namespace OpenAI086

variable {gap : ℝ}

/-- The blockwise side budgets sum to at most M when the scale blocks
are disjoint. This is the actual analogue of the label budget. -/
theorem v135_side_block_budget {d J : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (hc : D.core.card=3)
    (S : Fin J → Finset ℤ) (hS : ∀ b, S b ⊆ D.scales)
    (hdis : ∀ b c, b ≠ c → Disjoint (S b) (S c)) :
    (∑ b : Fin J, ∑ s ∈ S b, D.sideBudget s) ≤ D.M := by
  classical
  have he (b : Fin J) : (∑ s ∈ S b, D.sideBudget s) =
      ∑ s ∈ D.scales, if s ∈ S b then D.sideBudget s else 0 := by
    rw [← Finset.sum_filter]
    have h : D.scales.filter (fun s => s ∈ S b) = S b := by
      ext s
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hs => ⟨hS b hs,hs⟩⟩
    rw [h]
  calc
    _ = ∑ b : Fin J, ∑ s ∈ D.scales, if s ∈ S b then D.sideBudget s else 0 :=
      Finset.sum_congr rfl (fun b _ => he b)
    _ = ∑ s ∈ D.scales, ∑ b : Fin J, if s ∈ S b then D.sideBudget s else 0 := Finset.sum_comm
    _ ≤ ∑ s ∈ D.scales, D.sideBudget s := by
      apply Finset.sum_le_sum
      intro s hs
      rw [← Finset.sum_filter]
      let F := (Finset.univ : Finset (Fin J)).filter (fun b => s ∈ S b)
      have hf : F.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro b hb c hc'
        by_contra hne
        exact (Finset.disjoint_left.mp (hdis b c hne)) (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc').2
      have hf' : (F.card:ℝ) ≤ 1 := by exact_mod_cast hf
      calc
        _ = (F.card:ℝ)*D.sideBudget s := by simp [F]
        _ ≤ 1*D.sideBudget s := mul_le_mul_of_nonneg_right hf' (H.side_nonneg s hs)
        _ = _ := one_mul _
    _ ≤ _ := H.side_sum hc

/-- Full fixed core/side nonfuture estimate from the actual incidence
budget and disjoint scale blocks. -/
theorem v135_nonfuture_core_side {d J : ℕ} (D : V116ProgressionData d) (Cres α : ℝ)
    (H : V116SparseHypotheses D Cres gap) (hc : D.core.card=3) (hα : 0 ≤ α)
    (i : V116Role) (hi : i ∈ D.core) (S : Fin J → Finset ℤ)
    (hS : ∀ b, S b ⊆ D.scales) (hdis : ∀ b c, b ≠ c → Disjoint (S b) (S c))
    (A : Fin J → Finset ℝ) (hA : ∀ b, A b ⊆ D.labels i)
    (hcap : ∀ b, (∑ s ∈ S b, (D.count s:ℝ)) ≤ α*D.M^2) :
    (∑ b : Fin J, ∑ s ∈ S b,
      ((v124Restrict D (fun _ a => a i ∈ v119Nonfuture J A b)).count s:ℝ)) ≤
        Real.sqrt (D.L*α)*D.M^2 := by
  classical
  let x : Fin J → ℝ := fun b => (v119Nonfuture J A b).card
  let y : Fin J → ℝ := fun b => ∑ s ∈ S b, D.sideBudget s
  let m : Fin J → ℝ := fun b => ∑ s ∈ S b,
    ((v124Restrict D (fun _ a => a i ∈ v119Nonfuture J A b)).count s:ℝ)
  have hy : ∀ b, 0 ≤ y b := fun b => Finset.sum_nonneg (fun s hs => H.side_nonneg s (hS b hs))
  apply v52_nonfuture_pair_mass m x y α D.L D.M hα (by linarith [H.L_ge])
    (by linarith [H.M_ge]) (fun _ => by dsimp [x]; positivity) hy
    (fun _ => by dsimp [m]; positivity)
  · exact (v119_nonfuture_budget J A (D.labels i) hA).trans (H.label_bound i hi)
  · exact v135_side_block_budget D Cres H hc S hS hdis
  · intro b
    apply le_trans _ (hcap b)
    apply Finset.sum_le_sum
    intro s _
    dsimp [m,V116ProgressionData.count,v124Restrict]
    exact_mod_cast Finset.card_filter_le _ _
  · intro b
    have h := v135_core_side_mass D Cres H hc i hi (S b) (hS b) (v119Nonfuture J A b)
      (fun a ha => hA b (Finset.mem_filter.mp ha).1)
    calc
      _ ≤ x b*y b := h
      _ = 1*(x b*y b) := by ring
      _ ≤ D.L*(x b*y b) := mul_le_mul_of_nonneg_right H.L_ge (mul_nonneg (by dsimp [x]; positivity) (hy b))
      _ = _ := by ring

/-- Distinct labels in the actual first-range anchors inherit the
reserved separation at the minimum first-range radius. -/
theorem v136_anchor_separated {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i : V116Role) (hi : i ∈ D.core) (R : ℝ) (hR : ∀ s ∈ S, R ≤ D.radius s)
    (hSig : 0 ≤ D.Sig) (a b : ℝ) (ha : a ∈ v136Anchors D S i) (hb : b ∈ v136Anchors D S i)
    (hne : a ≠ b) (n : Fin d → ℤ) (hn : v116ShiftBound n D.Q) :
    D.Sig*R < |a-b+v116Shift n D.zeta| := by
  obtain ⟨s,hs,u,hu,heu⟩ := (v136_anchor_mem D S i a).mp ha
  obtain ⟨t,ht,v,hv,hev⟩ := (v136_anchor_mem D S i b).mp hb
  have hne' : u i ≠ v i := by simpa [heu,hev] using hne
  have hsep := H.separated i hi s (hS hs) t (hS ht) u hu v hv hne' n hn
  rw [heu,hev] at hsep
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hR s hs).trans (le_max_left _ _)) hSig) hsep

/-- Distinct last-range actual tuples. Pair uniqueness implies their
number is exactly the size of the union of pair images, and every
pair occurs at most L times. -/
theorem v137_distinct_tuples {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (ρ : ℝ) (hm : ρ*D.M^2/8 ≤ ∑ s ∈ S, (D.count s:ℝ)) :
    ρ*D.M^2/(8*D.L) ≤ ((S.biUnion D.tuples).card:ℝ) := by
  classical
  let F := S.biUnion D.tuples
  let P := v117BlockPairs D S i j
  have hP : P ⊆ F.image (fun a => (a i,a j)) := by
    intro p hp
    obtain ⟨s,hs,a,ha,h1,h2⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_image.mpr ⟨a,Finset.mem_biUnion.mpr ⟨s,hs,ha⟩,Prod.ext h1 h2⟩
  have hpc : P.card ≤ F.card := (Finset.card_le_card hP).trans Finset.card_image_le
  have hpc' : (P.card:ℝ) ≤ F.card := by exact_mod_cast hpc
  have h := v117_block_mass_le_edges D Cres H S hS i j hi hj hij
  have hL : 0 < D.L := lt_of_lt_of_le zero_lt_one H.L_ge
  apply (div_le_iff₀ (show 0 < 8*D.L by positivity)).mpr
  nlinarith only [hm.trans (h.trans (mul_le_mul_of_nonneg_left hpc' hL.le))]

/-- Same-translator output separation, using actual hereditary label
separation. The membership-to-shift reserve is the remaining input
from the finite neighborhood geometry. -/
theorem v142_same_translator_excluded {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (f g : V116Tuple) (hf : f ∈ D.tuples s) (hg : g ∈ D.tuples t)
    (i : V116Role) (hi : i ∈ D.core) (hne : f i ≠ g i)
    (a : ℝ) (n : Fin d → ℤ) (u : ℝ) (hn : v116ShiftBound n D.Q)
    (hbox : (a+f i)-(a+g i)= -v116Shift n D.zeta+u)
    (hu : |u| ≤ D.Sig*max (D.radius s) (D.radius t)) : False := by
  have he : f i-g i+v116Shift n D.zeta=u := by linarith
  have hh := H.separated i hi s hs t ht f hf g hg hne n hn
  rw [he] at hh
  exact (not_lt_of_ge hu) hh

end OpenAI086
