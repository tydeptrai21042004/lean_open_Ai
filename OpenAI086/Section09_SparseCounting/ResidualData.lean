import OpenAI086.Section09_SparseCounting.GridApproximation

/-! V124: actual tuple restrictions. Every sparse hypothesis is inherited
by deleting tuples. In particular the residual graph is still a graph of
the paper's data, rather than an independent graph oracle. -/
namespace OpenAI086

variable {gap : ℝ}

noncomputable def v124Restrict {d : ℕ} (D : V116ProgressionData d)
    (keep : ℤ → V116Tuple → Prop) : V116ProgressionData d := by
  classical
  exact { D with tuples := fun s => (D.tuples s).filter (keep s) }

theorem v124_restrict_mem {d : ℕ} (D : V116ProgressionData d)
    (keep : ℤ → V116Tuple → Prop) (s : ℤ) (a : V116Tuple) :
    a ∈ (v124Restrict D keep).tuples s ↔ a ∈ D.tuples s ∧ keep s a := by
  classical
  simp [v124Restrict]

theorem v124_pair_occurs_subset {d : ℕ} (D : V116ProgressionData d)
    (keep : ℤ → V116Tuple → Prop) (i j : V116Role) (a b : ℝ) :
    v116PairOccurrences (v124Restrict D keep) i j a b ⊆ v116PairOccurrences D i j a b := by
  classical
  intro s hs
  have h := Finset.mem_filter.mp hs
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (show (a,b) ∈ v116PairSet (v124Restrict D keep) i j s from h.2)
  exact Finset.mem_filter.mpr ⟨h.1,Finset.mem_image.mpr ⟨t,((v124_restrict_mem D keep s t).mp ht).1,he⟩⟩

theorem v124_incidence_le {d : ℕ} (D : V116ProgressionData d)
    (keep : ℤ → V116Tuple → Prop) (i : V116Role) (a : ℝ) (s : ℤ) :
    v116LabelIncidence (v124Restrict D keep) i a s ≤ v116LabelIncidence D i a s := by
  classical
  apply Finset.card_le_card
  intro t ht
  have h := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨((v124_restrict_mem D keep s t).mp h.1).1,h.2⟩

/-- All five assumptions survive arbitrary scale-dependent deletion. -/
theorem v124_restrict_hypotheses {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (keep : ℤ → V116Tuple → Prop) :
    V116SparseHypotheses (v124Restrict D keep) Cres gap := by
  classical
  refine { core_card := H.core_card, radius_pos := H.radius_pos, M_ge := H.M_ge,
    L_ge := H.L_ge, B_ge := H.B_ge, mu_pos := H.mu_pos, mu_le := H.mu_le,
    nu_ge := H.nu_ge, label_bound := H.label_bound, side_nonneg := H.side_nonneg,
    side_sum := H.side_sum, shift_reserve := H.shift_reserve,
    separation_reserve := H.separation_reserve, tuple_labels := ?_, pair_unique := ?_,
    pair_occurs := ?_, side_incidence := ?_, separated := ?_, annular := ?_, pure_shift_gap := ?_ }
  · intro s hs a ha
    exact H.tuple_labels s hs a ((v124_restrict_mem D keep s a).mp ha).1
  · intro i hi j hj hij s hs t ht a ha b hb h1 h2
    exact H.pair_unique i hi j hj hij s hs t ht a ((v124_restrict_mem D keep s a).mp ha).1
      b ((v124_restrict_mem D keep t b).mp hb).1 h1 h2
  · intro i hi j hj hij a b
    have hc := Finset.card_le_card (v124_pair_occurs_subset D keep i j a b)
    exact (show ((v116PairOccurrences (v124Restrict D keep) i j a b).card:ℝ) ≤
      (v116PairOccurrences D i j a b).card by exact_mod_cast hc).trans (H.pair_occurs i hi j hj hij a b)
  · intro hc s hs i hi a ha
    have hh := v124_incidence_le D keep i a s
    exact (show (v116LabelIncidence (v124Restrict D keep) i a s:ℝ) ≤
      v116LabelIncidence D i a s by exact_mod_cast hh).trans (H.side_incidence hc s hs i hi a ha)
  · intro i hi s hs t ht a ha b hb hab n hn
    exact H.separated i hi s hs t ht a ((v124_restrict_mem D keep s a).mp ha).1
      b ((v124_restrict_mem D keep t b).mp hb).1 hab n hn
  · intro s hs a ha T hT hc l hl
    exact H.annular s hs a ((v124_restrict_mem D keep s a).mp ha).1 T hT hc l hl
  · intro s hs ho n hn
    obtain ⟨a,ha⟩ := ho
    exact H.pure_shift_gap s hs ⟨a,((v124_restrict_mem D keep s a).mp ha).1⟩ n hn

/-- The residual mass directly supplies the simple edge-count bound. -/
theorem v124_residual_density {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (R : Finset ℝ) (κ : ℝ)
    (hm : κ*D.M^2 ≤ ∑ s ∈ S, ((v124Restrict D (fun _ a => a i ∈ R)).count s:ℝ)) :
    (κ/D.L)*D.M^2 ≤ ((v117BlockPairs (v124Restrict D (fun _ a => a i ∈ R)) S i j).card:ℝ) := by
  exact v117_block_density _ Cres (v124_restrict_hypotheses D Cres H _) S hS i j hi hj hij κ hm

/-- Bridge between the actual residual pair set and the adjacency
matrix mass used by dependent random choice. -/
theorem v124_edge_matrix_mass {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (S : Finset ℤ) (hS : S ⊆ D.scales)
    (i j k : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hk : k ∈ D.core)
    (hik : i ≠ k) (hjk : j ≠ k) :
    ((v117BlockPairs D S i j).card:ℝ) = ∑ v, v40Degree (v40GraphMatrix
      (v117BlockGraph D Cres H S hS i j k hi hj hk hik hjk)) v := by
  classical
  let U := {u : ℝ // u ∈ D.labels i}
  let V := {v : ℝ // v ∈ D.labels j}
  let G := v117BlockGraph D Cres H S hS i j k hi hj hk hik hjk
  let E := (Finset.univ : Finset (U × V)).filter (fun p => G.adjacent p.1 p.2)
  let f : U × V → ℝ × ℝ := fun p => (p.1.val,p.2.val)
  have hE : E.image f = v117BlockPairs D S i j := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hp
      have hq' := (Finset.mem_filter.mp hq).2
      rw [← he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q.1.property,q.2.property⟩,hq'⟩
    · intro hp
      have hp' := Finset.mem_filter.mp hp
      have hm := Finset.mem_product.mp hp'.1
      refine Finset.mem_image.mpr ⟨(⟨p.1,hm.1⟩,⟨p.2,hm.2⟩),?_,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp'.2⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hc : (E.image f).card = E.card := Finset.card_image_iff.mpr (fun a _ b _ he => hf he)
  rw [hE] at hc
  rw [hc]
  calc
    _ = ∑ p : U × V, if G.adjacent p.1 p.2 then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp [E]
    _ = _ := by
      simp only [Fintype.sum_prod_type, v40Degree, v40GraphMatrix]
      rw [Finset.sum_comm]
      rfl

end OpenAI086
