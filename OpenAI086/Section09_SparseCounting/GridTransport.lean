import OpenAI086.Compat
import OpenAI086.Section09_SparseCounting.SlabIntegration

/-! V132: coordinate-wise relabeling on the common grid. Preserve the
finite occurrence and pair-determination structure exactly. The relaxed
annular and pure-gap hypotheses still require their own transport,
since V116 fixes the wide pure-gap constants. -/
namespace OpenAI086

variable {gap : ℝ}

noncomputable def v132RoundedTuple (h : ℝ) (a : V116Tuple) : V116Tuple :=
  fun i => v123Round h (a i)

noncomputable def v132RoundedData {d : ℕ} (D : V116ProgressionData d) (h : ℝ) :
    V116ProgressionData d := by
  classical
  exact {D with labels := fun i => (D.labels i).image (v123Round h),
    tuples := fun s => (D.tuples s).image (v132RoundedTuple h),
    zeta := fun j => v123Round h (D.zeta j)}

/-- Rounding is injective on a separated label set at a sufficiently
fine step. The margin is stated for every label, including unused ones. -/
theorem v132_round_injective (A : Finset ℝ) (h : ℝ) (hh : 0 < h)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 12*h < |a-b|) :
    Set.InjOn (v123Round h) (↑A : Set ℝ) := by
  intro a ha b hb he
  by_contra hne
  have h1 := v123_round_error h a hh
  have h2 := v123_round_error h b hh
  have h3 := v24_abs_sub_le (v123Round h b-b) (v123Round h a-a)
  rw [show v123Round h b-b-(v123Round h a-a)=a-b by linarith [he]] at h3
  linarith [hsep a ha b hb hne]

theorem v132_tuple_injective {d : ℕ} (D : V116ProgressionData d) (Cres h : ℝ)
    (H : V116SparseHypotheses D Cres gap)
    (hinj : ∀ i ∈ D.core, Set.InjOn (v123Round h) (↑(D.labels i) : Set ℝ))
    (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (a b : V116Tuple) (ha : a ∈ D.tuples s) (hb : b ∈ D.tuples t)
    (he : v132RoundedTuple h a = v132RoundedTuple h b) : a=b := by
  funext i
  by_cases hi : i ∈ D.core
  · exact hinj i hi ((H.tuple_labels s hs a ha).1 i hi)
      ((H.tuple_labels t ht b hb).1 i hi) (congrFun he i)
  · rw [(H.tuple_labels s hs a ha).2 i hi,(H.tuple_labels t ht b hb).2 i hi]

theorem v132_count_preserved {d : ℕ} (D : V116ProgressionData d) (Cres h : ℝ)
    (H : V116SparseHypotheses D Cres gap)
    (hinj : ∀ i ∈ D.core, Set.InjOn (v123Round h) (↑(D.labels i) : Set ℝ))
    (s : ℤ) (hs : s ∈ D.scales) : (v132RoundedData D h).count s = D.count s := by
  classical
  change ((D.tuples s).image (v132RoundedTuple h)).card=(D.tuples s).card
  exact Finset.card_image_iff.mpr (fun a ha b hb he =>
    v132_tuple_injective D Cres h H hinj s s hs hs a b ha hb he)

theorem v132_pair_unique_preserved {d : ℕ} (D : V116ProgressionData d) (Cres h : ℝ)
    (H : V116SparseHypotheses D Cres gap)
    (hinj : ∀ i ∈ D.core, Set.InjOn (v123Round h) (↑(D.labels i) : Set ℝ))
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (s t : ℤ) (hs : s ∈ D.scales) (ht : t ∈ D.scales)
    (a b : V116Tuple) (ha : a ∈ (v132RoundedData D h).tuples s)
    (hb : b ∈ (v132RoundedData D h).tuples t) (h1 : a i=b i) (h2 : a j=b j) : a=b := by
  classical
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (show a ∈ (D.tuples s).image (v132RoundedTuple h) from ha)
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (show b ∈ (D.tuples t).image (v132RoundedTuple h) from hb)
  have hui := hinj i hi ((H.tuple_labels s hs u hu).1 i hi) ((H.tuple_labels t ht v hv).1 i hi) h1
  have huj := hinj j hj ((H.tuple_labels s hs u hu).1 j hj) ((H.tuple_labels t ht v hv).1 j hj) h2
  rw [H.pair_unique i hi j hj hij s hs t ht u hu v hv hui huj]

/-- The sparse-scale selection and total mass are unchanged by the
coordinate relabeling. This is a counting transport, not yet a
transport of all five analytic hypotheses. -/
theorem v132_sparse_mass_preserved {d : ℕ} (D : V116ProgressionData d) (Cres h δ : ℝ)
    (H : V116SparseHypotheses D Cres gap)
    (hinj : ∀ i ∈ D.core, Set.InjOn (v123Round h) (↑(D.labels i) : Set ℝ)) :
    (∑ s ∈ v117SparseScales (v132RoundedData D h) δ, ((v132RoundedData D h).count s:ℝ)) =
      ∑ s ∈ v117SparseScales D δ, (D.count s:ℝ) := by
  classical
  have he : v117SparseScales (v132RoundedData D h) δ = v117SparseScales D δ := by
    ext s
    simp only [v117SparseScales,Finset.mem_filter]
    change (s ∈ D.scales ∧ _) ↔ (s ∈ D.scales ∧ _)
    constructor
    · rintro ⟨hs,hc⟩
      rw [v132_count_preserved D Cres h H hinj s hs] at hc
      exact ⟨hs,hc⟩
    · rintro ⟨hs,hc⟩
      refine ⟨hs,?_⟩
      rw [v132_count_preserved D Cres h H hinj s hs]
      exact hc
  rw [he]
  apply Finset.sum_congr rfl
  intro s hs
  rw [v132_count_preserved D Cres h H hinj s (Finset.mem_filter.mp hs).1]

end OpenAI086
