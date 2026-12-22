import Mathlib

/-! Small lemmas that the project used under names absent from the pinned
Mathlib commit `fbc1661a`. -/

namespace OpenAI086

/-- `|a - b| ≤ |a| + |b|`. -/
theorem v24_abs_sub_le {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (a b : α) : |a - b| ≤ |a| + |b| := by
  have h := abs_add_le a (-b)
  rwa [abs_neg, ← sub_eq_add_neg] at h

/-- A finite union costs at most the sum of the costs of its members. -/
theorem v24_sum_biUnion_le_sum {ι κ M : Type*} [DecidableEq κ] [AddCommMonoid M]
    [PartialOrder M] [CanonicallyOrderedAdd M] [IsOrderedAddMonoid M]
    (s : Finset ι) (t : ι → Finset κ) (f : κ → M) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h : (∑ x ∈ t a ∪ s.biUnion t, f x) ≤
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      exact le_self_add
    exact h.trans (add_le_add le_rfl ih)

end OpenAI086
