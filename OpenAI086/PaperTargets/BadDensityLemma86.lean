import OpenAI086.PaperTargets.EntryRankLemma85
import OpenAI086.Foundations.FullBadHeightReindex

/-! V238.28: direct real floor-log proof candidate for the corrected
Lemma 8.6 (p.70). No finite ambient label cap or integer-log equivalence
is assumed. The terminal P ⊆ C condition is explicit in the target. -/
namespace OpenAI086
open scoped BigOperators
universe u
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Actual floor-logarithm is monotone on positive cardinalities. -/
theorem v23828_floor_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ⌊Real.log (a:ℝ) / Real.log (11/10:ℝ)⌋ ≤
      ⌊Real.log (b:ℝ) / Real.log (11/10:ℝ)⌋ := by
  have hp : 0 < Real.log (11/10:ℝ) := Real.log_pos (by norm_num)
  apply Int.floor_mono
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)) hp.le

/-- Every nonempty set below the cardinality cap has a rank between 0 and L. -/
theorem v23828_floor_bounds {α : Type u} (S : Finset α) (M : ℕ)
    (hs : S.Nonempty) (hc : S.card ≤ M) :
    0 ≤ v228FloorLog S ∧
      (v228FloorLog S : ℝ) ≤ (⌊Real.log (M:ℝ) / Real.log (11/10:ℝ)⌋ : ℤ) := by
  have hpos : 0 < S.card := Finset.card_pos.mpr hs
  have hone : (1:ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
  have hp : 0 < Real.log (11/10:ℝ) := Real.log_pos (by norm_num)
  constructor
  · unfold v228FloorLog
    exact Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg hone) hp.le)
  · exact_mod_cast v23828_floor_mono hpos hc

/-- The true union predicate, using integer floor logs rather than an
executable proxy, is controlled by the two separate budgets. -/
theorem v23828_bad_point {α : Type u} [DecidableEq α]
    (Pold Pnew C X Y : Finset α) (hs : Pold.Nonempty)
    (hOld : Pold ⊆ Pnew) (hNew : Pnew ⊆ C) (β : ℝ) (hβ : 0 < β) :
    (if v228FloorLog Pold ≠ v228FloorLog C ∨
        β < (((X ∪ Y) ∩ C).card : ℝ) / C.card then (1:ℝ) else 0) ≤
      ((v228FloorLog Pnew:ℝ)-(v228FloorLog Pold:ℝ)) +
      (((Y ∩ C).card:ℝ)/C.card)/β +
      (((v228FloorLog C:ℝ)-(v228FloorLog Pnew:ℝ)) + (((X ∩ C).card:ℝ)/C.card)/β) := by
  classical
  have ha := v23828_floor_mono (Finset.card_pos.mpr hs) (Finset.card_le_card hOld)
  have hb := v23828_floor_mono (Finset.card_pos.mpr (hs.mono hOld)) (Finset.card_le_card hNew)
  change v228FloorLog Pold ≤ v228FloorLog Pnew at ha
  change v228FloorLog Pnew ≤ v228FloorLog C at hb
  have ha' : (v228FloorLog Pold:ℝ) ≤ (v228FloorLog Pnew:ℝ) := by exact_mod_cast ha
  have hb' : (v228FloorLog Pnew:ℝ) ≤ (v228FloorLog C:ℝ) := by exact_mod_cast hb
  have hx : 0 ≤ (((X ∩ C).card:ℝ)/C.card)/β := by positivity
  have hy : 0 ≤ (((Y ∩ C).card:ℝ)/C.card)/β := by positivity
  split_ifs with ht
  · rcases ht with hne | hd
    · have hgap : v228FloorLog Pold + 1 ≤ v228FloorLog C := by omega
      have hgap' : (v228FloorLog Pold:ℝ)+1 ≤ (v228FloorLog C:ℝ) := by exact_mod_cast hgap
      linarith
    · have hu := finite_exceptional_union_fraction_le X Y C
      have hsum : 1 ≤ (((X ∩ C).card:ℝ)/C.card + ((Y ∩ C).card:ℝ)/C.card)/β :=
        (le_div_iff₀ hβ).2 (by linarith)
      rw [add_div] at hsum
      linarith
  · linarith

/-- Exact count of the full bad-height predicate as a sum of indicators. -/
theorem v23828_bad_count {α : Type u} [DecidableEq α]
    (P C Y : ℕ → ℕ → Finset α) (X : ℕ → Finset α) (Δ J i : ℕ) (β : ℝ) :
    (((Finset.range (J+1)).filter (v228BadHeight P C Y X Δ β i)).card:ℝ) =
      ∑ h ∈ Finset.range (J+1), if v228BadHeight P C Y X Δ β i h then (1:ℝ) else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp

/-- Full arbitrary-label corrected Lemma 8.6. The two harmonic bounds are
proved by Lemma 8.5, applied to actual intersections with CURRENT sets. -/
theorem v23828_lemma86_corrected_candidate : V228Lemma86CorrectedGoal.{u} := by
  classical
  intro α inst N J Δ M δ β A B P C Y X hN hδ hδ1 hβ hβ1 hΔ hΔJ hM hA hB hsets hnest hchain hX hY hdisj hbad
  dsimp only
  intro habsorb
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  let H := J+1-Δ
  have hH : 0 < H := by dsimp [H]; omega
  have hlen : H+Δ = J+1 := by dsimp [H]; omega
  let L : ℝ := (⌊Real.log (M:ℝ) / Real.log (11/10:ℝ)⌋ : ℤ)
  let HM := finiteHarmonic M
  let p (i h : ℕ) : ℝ := v228FloorLog (P i h)
  let c (i h : ℕ) : ℝ := v228FloorLog (C i h)
  let fy (i : Fin (n+1)) (h : Fin H) : ℝ :=
    (((Y i.val (h.val+Δ) ∩ C i.val (h.val+Δ)).card:ℝ) / (C i.val (h.val+Δ)).card)
  let fx (i : Fin (n+1)) (h : Fin H) : ℝ :=
    (((X i.val ∩ C i.val (h.val+Δ)).card:ℝ) / (C i.val (h.val+Δ)).card)
  let bad (i : Fin (n+1)) (h : Fin H) : ℝ :=
    if v228BadHeight P C Y X Δ β i.val (h.val+Δ) then 1 else 0
  have hpbound (i h : ℕ) (hi : i < n+1) (hh : h ≤ J) : 0 ≤ p i h ∧ p i h ≤ L := by
    have hb := v23828_floor_bounds (P i h) M (hsets i hi h hh).1 (hsets i hi h hh).2.2.1
    exact ⟨by exact_mod_cast hb.1, hb.2⟩
  have hcbound (i h : ℕ) (hi : i < n+1) (hh : h ≤ J) : 0 ≤ c i h ∧ c i h ≤ L := by
    have hb := v23828_floor_bounds (C i h) M (hsets i hi h hh).2.1 (hsets i hi h hh).2.2.2.1
    exact ⟨by exact_mod_cast hb.1, hb.2⟩
  have hYsum (i : Fin (n+1)) : (∑ h : Fin H, fy i h) ≤ A*HM := by
    apply v23827_lemma85 α H M A (fun h : Fin H => C i.val (h.val+Δ))
      (fun h : Fin H => Y i.val (h.val+Δ) ∩ C i.val (h.val+Δ)) hM hA
    · intro a b hab
      exact (hnest i.val i.isLt (a.val+Δ) (b.val+Δ) (by omega) (by omega)).2
    · intro h
      have hs := hsets i.val i.isLt (h.val+Δ) (by omega)
      exact ⟨hs.2.1, hs.2.2.2.1, Finset.inter_subset_right⟩
    · intro a
      by_cases ha : a ∈ X i.val
      · have hn (h : Fin H) : a ∉ Y i.val (h.val+Δ) := fun hy =>
          Finset.disjoint_left.mp (hdisj i.val i.isLt (h.val+Δ) (by omega)) hy ha
        simpa [Finset.mem_inter, hn] using hA
      · have hall := hY i.val i.isLt a ha
        have hsplit : (∑ h ∈ Finset.range (J+1), if a ∈ Y i.val h then (1:ℝ) else 0) =
            (∑ h ∈ Finset.range Δ, if a ∈ Y i.val h then (1:ℝ) else 0) +
            ∑ h ∈ Finset.range H, if a ∈ Y i.val (h+Δ) then (1:ℝ) else 0 := by
          rw [← hlen, Nat.add_comm H Δ, Finset.sum_range_add]
          simp only [Nat.add_comm Δ]
        have hnon : 0 ≤ ∑ h ∈ Finset.range Δ, if a ∈ Y i.val h then (1:ℝ) else 0 := by
          apply Finset.sum_nonneg; intro h hh; split_ifs <;> norm_num
        rw [hsplit] at hall
        calc
          _ ≤ ∑ h : Fin H, if a ∈ Y i.val (h.val+Δ) then (1:ℝ) else 0 := by
            apply Finset.sum_le_sum; intro h hh
            by_cases he : a ∈ Y i.val (h.val+Δ) <;> simp [Finset.mem_inter, he]
          _ ≤ A := by rw [Fin.sum_univ_eq_sum_range]; linarith
  have hXsum (h : Fin H) : (∑ i : Fin (n+1), fx i h) ≤ B*HM := by
    apply v23827_lemma85 α (n+1) M B (fun i : Fin (n+1) => C i.val (h.val+Δ))
      (fun i : Fin (n+1) => X i.val ∩ C i.val (h.val+Δ)) hM hB
    · apply Fin.monotone_iff_le_succ.mpr
      intro i
      exact (hchain i.val (by omega) (h.val+Δ) (by omega)).trans
        (hsets (i.val+1) (by omega) (h.val+Δ) (by omega)).2.2.2.2
    · intro i
      have hs := hsets i.val i.isLt (h.val+Δ) (by omega)
      exact ⟨hs.2.1,hs.2.2.2.1,Finset.inter_subset_right⟩
    · intro a
      calc
        _ ≤ ∑ i : Fin (n+1), if a ∈ X i.val then (1:ℝ) else 0 := by
          apply Finset.sum_le_sum; intro i hi
          by_cases he : a ∈ X i.val <;> simp [Finset.mem_inter,he]
        _ ≤ B := by rw [Fin.sum_univ_eq_sum_range]; exact hX a
  have hR : 0 ≤ L + B*HM/β := by
    have hL := (hpbound 0 0 (by omega) (by omega)).1.trans (hpbound 0 0 (by omega) (by omega)).2
    have hhm : 0 ≤ HM := by dsimp [HM,finiteHarmonic]; positivity
    exact add_nonneg hL (div_nonneg (mul_nonneg hB hhm) hβ.le)
  have hab : 2*((Δ:ℝ)+((Δ:ℝ)*L+A*HM/β)) ≤ δ*((H+Δ:ℕ):ℝ) := by
    rw [hlen]; push_cast
    have h := (div_le_iff₀ hδ).mp habsorb
    dsimp [L,HM]
    rw [inv_eq_one_div] at h
    have he : (1/β)*A*finiteHarmonic M = A*finiteHarmonic M/β := by ring
    rw [he] at h
    linarith
  have hlow (i : Fin (n+1)) : δ*((H+Δ:ℕ):ℝ) < (Δ:ℝ)+∑ h : Fin H, bad i h := by
    have hh := hbad i.val i.isLt
    rw [v23828_bad_count] at hh
    have he : (∑ h ∈ Finset.range (J+1), if v228BadHeight P C Y X Δ β i.val h then (1:ℝ) else 0) =
        (Δ:ℝ)+∑ h : Fin H, bad i h := by
      rw [← hlen, Nat.add_comm H Δ, Finset.sum_range_add, Fin.sum_univ_eq_sum_range]
      have hfirst : (∑ h ∈ Finset.range Δ, if v228BadHeight P C Y X Δ β i.val h then (1:ℝ) else 0) = (Δ:ℝ) := by
        calc
          _ = ∑ _h ∈ Finset.range Δ, (1:ℝ) := by
            apply Finset.sum_congr rfl; intro h hh
            simp [v228BadHeight,Finset.mem_range.mp hh]
          _ = _ := by simp
      rw [hfirst]
      simp [bad,Nat.add_comm]
    rw [he] at hh
    rw [hlen]; push_cast; exact hh
  have hv (i : Fin (n+1)) :
      (∑ h : Fin H, (p i.val (h.val+Δ)-p i.val h.val)+fy i h/β) ≤ (Δ:ℝ)*L+A*HM/β := by
    have ht := finite_height_lag_budget (p i.val) Δ H L
      (fun r hr => (hpbound i.val r i.isLt (by omega)).1)
      (fun r hr => (hpbound i.val (H+r) i.isLt (by omega)).2)
    have hf := div_le_div_of_nonneg_right (hYsum i) hβ.le
    rw [Finset.sum_add_distrib, Finset.sum_div, Fin.sum_univ_eq_sum_range (fun h : ℕ => p i.val (h+Δ)-p i.val h) H]
    linarith
  have hh (h : Fin H) :
      (∑ i : Fin (n+1), (c i.val (h.val+Δ)-p i.val (h.val+Δ))+fx i h/β) ≤ L+B*HM/β := by
    have hmono (i : ℕ) (hi : i < n) : c i (h.val+Δ) ≤ p (i+1) (h.val+Δ) := by
      have hs := (hsets i (by omega) (h.val+Δ) (by omega)).2.1
      have hm := v23828_floor_mono (Finset.card_pos.mpr hs)
        (Finset.card_le_card (hchain i (by omega) (h.val+Δ) (by omega)))
      exact_mod_cast hm
    have ht := real_interleaved_gap_telescope n (fun i => p i (h.val+Δ)) (fun i => c i (h.val+Δ)) hmono
    have ha := (hpbound 0 (h.val+Δ) (by omega) (by omega)).1
    have hb := (hcbound n (h.val+Δ) (by omega) (by omega)).2
    have hf := div_le_div_of_nonneg_right (hXsum h) hβ.le
    rw [Finset.sum_add_distrib, Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i : ℕ => c i (h.val+Δ)-p i (h.val+Δ)) (n+1)]
    linarith
  have hp (i : Fin (n+1)) (h : Fin H) : bad i h ≤
      ((p i.val (h.val+Δ)-p i.val h.val)+fy i h/β) +
      ((c i.val (h.val+Δ)-p i.val (h.val+Δ))+fx i h/β) := by
    have hs := v23828_bad_point (P i.val h.val) (P i.val (h.val+Δ)) (C i.val (h.val+Δ))
      (X i.val) (Y i.val (h.val+Δ)) (hsets i.val i.isLt h.val (by omega)).1
      (hnest i.val i.isLt h.val (h.val+Δ) (by omega) (by omega)).1
      (hsets i.val i.isLt (h.val+Δ) (by omega)).2.2.2.2 β hβ
    simpa [bad,v228BadHeight,show ¬ h.val+Δ < Δ by omega,p,c,fx,fy] using hs
  have hout := bad_density_with_initial_heights_strict n H Δ δ ((Δ:ℝ)*L+A*HM/β)
    (L+B*HM/β) (fun i h => (p i.val (h.val+Δ)-p i.val h.val)+fy i h/β)
    (fun i h => (c i.val (h.val+Δ)-p i.val (h.val+Δ))+fx i h/β) bad
    hδ hH hR hab hlow hp hv hh
  convert hout using 1 <;> dsimp [L,HM] <;> ring

end
end OpenAI086

#print axioms OpenAI086.v23828_floor_mono
#print axioms OpenAI086.v23828_floor_bounds
#print axioms OpenAI086.v23828_bad_point
#print axioms OpenAI086.v23828_bad_count
#print axioms OpenAI086.v23828_lemma86_corrected_candidate
