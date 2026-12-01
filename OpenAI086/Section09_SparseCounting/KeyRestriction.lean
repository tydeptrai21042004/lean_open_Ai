import OpenAI086.Section09_SparseCounting.CombinationCount

/-! V202: restrict the actual tuple record to one future key. This
makes the occurrence mass used in the four-range argument exactly the
one summed by v200_total_mass, rather than a separate model count. -/
namespace OpenAI086

noncomputable def v202KeyData {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ)
    (key : V150Key J K) : V116ProgressionData d :=
  v124Restrict D (fun s a => s ∈ S key.1 ∧
    (∀ i ∈ D.core, a i ∈ v150Own C key.1 i) ∧ v150Fits D C key.1 a key)

theorem v202_key_hypotheses {d J K : ℕ} (D : V116ProgressionData d)
    (Cres gap : ℝ) (HD : V116SparseHypotheses D Cres gap)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (key : V150Key J K) :
    V116SparseHypotheses (v202KeyData D C S key) Cres gap :=
  v124_restrict_hypotheses D Cres HD _

theorem v202_key_tuple_eq {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (key : V150Key J K)
    (s : ℤ) (hs : s ∈ S key.1) :
    (v202KeyData D C S key).tuples s =
      (v200Covered D C key.1 s).filter (fun a => v150Fits D C key.1 a key) := by
  classical
  ext a
  simp only [v202KeyData,v124_restrict_mem,v200Covered,Finset.mem_filter,hs,true_and]
  tauto

theorem v202_key_mass_eq {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (key : V150Key J K) :
    (∑ s ∈ S key.1, ((v202KeyData D C S key).count s:ℝ)) = v200KeyMass D C S key := by
  classical
  unfold v200KeyMass V116ProgressionData.count
  apply Finset.sum_congr rfl
  intro s hs
  rw [v202_key_tuple_eq D C S key s hs]

/-- Every tuple in the restricted record supplies the three actual
future-cover memberships in its own key. -/
theorem v202_key_membership {d J K : ℕ} (D : V116ProgressionData d)
    (C : Fin J → Fin 4 → Fin K → Finset ℝ) (S : Fin J → Finset ℤ) (key : V150Key J K)
    (s : ℤ) (a : V116Tuple) (ha : a ∈ (v202KeyData D C S key).tuples s) :
    s ∈ S key.1 ∧ v150Fits D C key.1 a key := by
  have hx := (v124_restrict_mem D _ s a).mp ha
  exact ⟨hx.2.1,hx.2.2.2⟩

end OpenAI086
