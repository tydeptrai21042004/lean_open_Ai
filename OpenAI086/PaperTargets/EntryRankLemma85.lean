import OpenAI086.PaperTargets.ExactStatements
import OpenAI086.Finite.FiniteChronologicalChain

/-! V238.27: manuscript Lemma 8.5, pp.69–70. Relabel only the terminal
set, not the whole ambient label type. The two conclusions have proof
bodies; elaboration and semantic certification remain pending. -/
namespace OpenAI086
open scoped BigOperators
universe u

/-- The range-indexed and Fin-indexed harmonic sums agree. -/
theorem v23827_harmonic_eq (M : ℕ) : finiteRankHarmonic M = finiteHarmonic M := by
  unfold finiteRankHarmonic finiteHarmonic
  rw [Fin.sum_univ_eq_sum_range]

/-- A finite set of at most M labels admits a coding into Fin M which is
injective on that set; labels outside it are irrelevant. -/
theorem v23827_terminal_code {α : Type u} [DecidableEq α] (U : Finset α)
    (M : ℕ) (hM : 1 ≤ M) (hU : U.card ≤ M) :
    ∃ c : α → Fin M, Set.InjOn c (↑U : Set α) := by
  classical
  let e := Fintype.equivFin {a : α // a ∈ U}
  have hc : Fintype.card {a : α // a ∈ U} ≤ M := by simpa using hU
  let c : α → Fin M := fun a => if ha : a ∈ U then
    ⟨(e ⟨a,ha⟩).val, (e ⟨a,ha⟩).isLt.trans_le hc⟩ else ⟨0, by omega⟩
  refine ⟨c, ?_⟩
  intro a ha b hb hab
  change a ∈ U at ha
  change b ∈ U at hb
  have hval := congrArg Fin.val hab
  simp only [c, dif_pos ha, dif_pos hb] at hval
  exact congrArg Subtype.val (e.injective (Fin.ext hval))

/-- Coding on the common terminal set preserves all incidences of an
encoded label. If the label is outside the encoded terminal set it never
occurs. This proves the harmonic bound on the original arbitrary labels. -/
theorem v23827_lemma85 : V228Lemma85Goal.{u} := by
  classical
  intro α inst T M A S X hM hA hm hSX hinc
  by_cases ht : T = 0
  · subst T
    have hh : 0 ≤ finiteHarmonic M := by
      unfold finiteHarmonic
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    simpa using mul_nonneg hA hh
  have hT : 0 < T := Nat.pos_of_ne_zero ht
  let last : Fin T := ⟨T-1, by omega⟩
  let U := S last
  have hSU (t : Fin T) : S t ⊆ U := by
    apply hm
    change t.val ≤ T-1
    omega
  have hXU (t : Fin T) : X t ⊆ U := (hSX t).2.2.trans (hSU t)
  obtain ⟨c,hc⟩ := v23827_terminal_code U M hM (hSX last).2.1
  let S' (t : Fin T) := (S t).image c
  let X' (t : Fin T) := (X t).image c
  have hmono : Monotone S' := fun a b hab => Finset.image_subset_image (hm hab)
  have hsub (t : Fin T) : X' t ⊆ S' t := Finset.image_subset_image (hSX t).2.2
  have hcardS (t : Fin T) : (S' t).card = (S t).card :=
    Finset.card_image_iff.mpr (fun a ha b hb he => hc (hSU t ha) (hSU t hb) he)
  have hcardX (t : Fin T) : (X' t).card = (X t).card :=
    Finset.card_image_iff.mpr (fun a ha b hb he => hc (hXU t ha) (hXU t hb) he)
  have hinter (t : Fin T) : X' t ∩ S' t = X' t := Finset.inter_eq_left.mpr (hsub t)
  have hi : ∀ r : Fin M, (∑ t : Fin T, if r ∈ X' t ∩ S' t then (1:ℝ) else 0) ≤ A := by
    intro r
    simp_rw [hinter]
    by_cases hr : r ∈ U.image c
    · obtain ⟨a,ha,har⟩ := Finset.mem_image.mp hr
      have hmem (t : Fin T) : r ∈ X' t ↔ a ∈ X t := by
        constructor
        · intro hx
          obtain ⟨b,hb,hbr⟩ := Finset.mem_image.mp hx
          have hba : b = a := hc (hXU t hb) ha (hbr.trans har.symm)
          rwa [hba] at hb
        · intro hx
          exact Finset.mem_image.mpr ⟨a,hx,har⟩
      simpa only [hmem] using hinc a
    · have hnot (t : Fin T) : r ∉ X' t := fun h => hr (Finset.image_subset_image (hXU t) h)
      simp [hnot, hA]
  have h := finite_chronological_harmonic_density S' X' hmono A hi
  simpa only [hinter, hcardX, hcardS, v23827_harmonic_eq] using h

/-- Integrating 1/x over the preceding unit interval dominates 1/(n+1).
Here the same inequality is obtained algebraically from log x ≤ x-1. -/
theorem v23827_log_step (n : ℕ) (hn : 1 ≤ n) :
    (1:ℝ)/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1) - Real.log (n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnp : (0:ℝ) < (n:ℝ)+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hn' hnp)
  rw [Real.log_div hn'.ne' hnp.ne'] at h
  have he : (n:ℝ)/((n:ℝ)+1)-1 = -(1/((n:ℝ)+1)) := by
    field_simp [hnp.ne'] <;> ring
  rw [he] at h
  linarith

/-- The logarithmic bound in the final assertion of Lemma 8.5. -/
theorem v23827_harmonic_log : V228HarmonicGoal := by
  intro M hM
  induction M with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num [finiteHarmonic]
    · have hn' : 1 ≤ n := by omega
      have hi := ih hn'
      have hs := v23827_log_step n hn'
      unfold finiteHarmonic at hi ⊢
      rw [Finset.sum_range_succ]
      push_cast
      linarith

/-- Both numbered conclusions in one independent manuscript-facing target.
The paper permits real M; the integer statement is the floor-cardinality
version, with real-bound monotonicity handled separately below. -/
def V23827Lemma85Goal : Prop := V228Lemma85Goal.{u} ∧ V228HarmonicGoal

theorem v23827_lemma85_candidate : V23827Lemma85Goal.{u} :=
  ⟨v23827_lemma85, v23827_harmonic_log⟩

/-- A real cap M ≥ 1 reduces to the natural floor with no loss in H_M. -/
theorem v23827_real_harmonic (M : ℝ) (hM : 1 ≤ M) :
    finiteHarmonic ⌊M⌋₊ ≤ 1 + Real.log M := by
  have hn : 1 ≤ ⌊M⌋₊ := by
    by_contra h
    have hz : ⌊M⌋₊ = 0 := by omega
    have ht := Nat.lt_floor_add_one M
    rw [hz] at ht
    norm_num at ht
    linarith
  have hpos : (0:ℝ) < (⌊M⌋₊ : ℕ) := by exact_mod_cast (show 0 < ⌊M⌋₊ by omega)
  have hle : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le (by positivity)
  exact (v23827_harmonic_log _ hn).trans (add_le_add_right (Real.log_le_log hpos hle) 1)

/-- Manuscript formulation including a real cardinality cap M, not merely
an integer cap. The floor in the denominator sum is exactly the paper's H_M. -/
def V23827Lemma85RealGoal : Prop :=
  ∀ (α : Type u) [DecidableEq α] (T : ℕ) (M A : ℝ)
    (S X : Fin T → Finset α),
    1 ≤ M → 0 ≤ A → Monotone S →
    (∀ t, (S t).Nonempty ∧ ((S t).card : ℝ) ≤ M ∧ X t ⊆ S t) →
    (∀ a : α, (∑ t : Fin T, if a ∈ X t then (1 : ℝ) else 0) ≤ A) →
    (∑ t : Fin T, ((X t).card : ℝ) / ((S t).card : ℝ)) ≤ A * finiteHarmonic ⌊M⌋₊ ∧
    finiteHarmonic ⌊M⌋₊ ≤ 1 + Real.log M

/-- For nested sets the per-time cardinality cap is equivalent to the cap
on the terminal set. The case T=0 is allowed and contributes zero. -/
theorem v23827_lemma85_real_candidate : V23827Lemma85RealGoal.{u} := by
  intro α inst T M A S X hM hA hm hSX hi
  have hf (k : ℕ) (hk : (k : ℝ) ≤ M) : k ≤ ⌊M⌋₊ := by
    by_contra h
    have hn : ⌊M⌋₊ + 1 ≤ k := by omega
    have hn' : (⌊M⌋₊ : ℝ) + 1 ≤ k := by exact_mod_cast hn
    have ht := Nat.lt_floor_add_one M
    linarith
  have hfloor : 1 ≤ ⌊M⌋₊ := hf 1 (by simpa using hM)
  exact ⟨v23827_lemma85 α T ⌊M⌋₊ A S X hfloor hA hm
    (fun t => ⟨(hSX t).1, hf _ (hSX t).2.1, (hSX t).2.2⟩) hi,
    v23827_real_harmonic M hM⟩

end OpenAI086

#print axioms OpenAI086.v23827_lemma85_candidate
#print axioms OpenAI086.v23827_real_harmonic
#print axioms OpenAI086.v23827_lemma85_real_candidate
