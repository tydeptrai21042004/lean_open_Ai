import OpenAI086.Manuscript.Lemma62

/-!
# The ambient tag graph of Section 6.1 (pp. 39-40)

This file connects Lemma 6.2 (`TagPath.path_endpoints`) with the distance `PathData.d` used in
Lemmas 6.3 and 6.4.

* `split_scale`: shrinking the interval (`|c| ≤ 1`) keeps the splitting (2), since `V` scales
  by `c` and `Λ` by `c²`.  Hence **edges persist** and the distance is nonincreasing in depth.
* `split_reindex`, `close_symm`: the splitting (2) is symmetric in the two tags.
* `Walk`, `gd`: walks and the graph distance truncated at `K` (the value `K + 1` stands for
  "far"; every use only compares it with `1` or with path lengths `≤ K`).
* `gd_nonneg`, `gd_self`, `gd_symm`, `gd_tri`, `gd_anti`: exactly the fields `d_nonneg`,
  `d_self`, `d_symm`, `d_tri`, `d_anti` required by `Mask.PathData`.
* `endpoints_of_gd`: tags at distance `≤ L` satisfy (2) at height `pathH L ((L+2)·dmax) H`
  (Lemma 6.2 in the form used later).
-/

namespace OpenAI086.Manuscript.TagGraph

open Finset Matrix TagPath Cramer
open scoped Classical

noncomputable section

/-! ### Scaling and symmetry of the splitting -/

section Split

variable {α β : Type*} [Fintype α] [Fintype β]

theorem bf_smul_left (C : Matrix α α ℚ) (c : ℝ) (x y : α → ℝ) :
    bf C (c • x) y = c * bf C x y := by
  unfold bf
  rw [smul_dotProduct, smul_eq_mul]

theorem bf_smul_right (C : Matrix α α ℚ) (c : ℝ) (x y : α → ℝ) :
    bf C x (c • y) = c * bf C x y := by
  unfold bf
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem sk_smul (C : Matrix α α ℚ) (c : ℝ) (x y : α → ℝ) :
    sk C (c • x) (c • y) = c ^ 2 * sk C x y := by
  unfold sk
  rw [bf_smul_left, bf_smul_right, bf_smul_left, bf_smul_right]
  ring

theorem eff_smul (L : ℝ) (C : Matrix α α ℚ) (c : ℝ) (V f : α → ℝ) :
    eff (c ^ 2 * L) C (c • V) (c • f) = c ^ 2 * eff L C V f := by
  unfold eff
  rw [← smul_sub, sk_smul, bf_smul_left, bf_smul_right]
  ring

/-- **Edges persist**: a shorter interval keeps the splitting with the same projection. -/
theorem split_scale {C : Matrix α α ℚ} {V : α → ℝ} {L : ℝ} {H : ℕ} (h : Split C V L H)
    {c : ℝ} (hc : |c| ≤ 1) : Split C (c • V) (c ^ 2 * L) H := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hP : rm P *ᵥ (c • V) = c • (rm P *ᵥ V) := mulVec_smul _ _ _
  have hc2 : c ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg c) hc
  refine ⟨P, h1, h2, h3, h4, h5, fun i => ?_, ?_⟩
  · rw [hP, ← smul_sub]
    show |c * (V - rm P *ᵥ V) i| ≤ _
    rw [abs_mul]
    calc |c| * |(V - rm P *ᵥ V) i| ≤ 1 * (H : ℝ) :=
          mul_le_mul hc (h6 i) (abs_nonneg _) zero_le_one
      _ = (H : ℝ) := one_mul _
  · rw [hP, eff_smul, abs_mul, abs_of_nonneg (sq_nonneg c)]
    calc c ^ 2 * |eff L C V (rm P *ᵥ V)| ≤ 1 * (H : ℝ) :=
          mul_le_mul hc2 h7 (abs_nonneg _) zero_le_one
      _ = (H : ℝ) := one_mul _

theorem rm_submatrix {m n : Type*} (P : Matrix m m ℚ) (σ : n ≃ m) :
    rm (P.submatrix σ σ) = (rm P).submatrix σ σ := by
  ext i j
  rfl

theorem bf_reindex_neg (C : Matrix α α ℚ) (σ : β ≃ α) (x y : α → ℝ) :
    bf (-(C.submatrix σ σ)) (x ∘ σ) (y ∘ σ) = -bf C x y := by
  rw [bf_eq_sum, bf_eq_sum]
  have e : ∀ a b : β, (x ∘ σ) a * (((-(C.submatrix σ σ)) a b : ℚ) * (y ∘ σ) b) =
      -(x (σ a) * ((C (σ a) (σ b) : ℝ) * y (σ b))) := by
    intro a b
    have e1 : (-(C.submatrix σ σ)) a b = -(C (σ a) (σ b)) := rfl
    show x (σ a) * ((((-(C.submatrix σ σ)) a b : ℚ) : ℝ) * y (σ b)) = _
    rw [e1, Rat.cast_neg]
    ring
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => e a b]
  rw [← sum_neg_distrib]
  have e2 : ∀ a : β, ∑ b : β, -(x (σ a) * ((C (σ a) (σ b) : ℝ) * y (σ b))) =
      -∑ b : α, x (σ a) * ((C (σ a) b : ℝ) * y b) := by
    intro a
    rw [sum_neg_distrib]
    congr 1
    exact Equiv.sum_comp σ fun b => x (σ a) * ((C (σ a) b : ℝ) * y b)
  rw [sum_congr rfl fun a _ => e2 a]
  have e3 := Equiv.sum_comp σ fun a => -∑ b : α, x a * ((C a b : ℝ) * y b)
  rw [e3]

theorem sk_reindex_neg (C : Matrix α α ℚ) (σ : β ≃ α) (x y : α → ℝ) :
    sk (-(C.submatrix σ σ)) (x ∘ σ) (y ∘ σ) = -sk C x y := by
  unfold sk
  rw [bf_reindex_neg, bf_reindex_neg]
  ring

/-- Reindexing and negating the curvature keeps the splitting, with `Λ ↦ -Λ`. -/
theorem split_reindex {C : Matrix α α ℚ} {V : α → ℝ} {L : ℝ} {H : ℕ} (h : Split C V L H)
    (σ : β ≃ α) : Split (-(C.submatrix σ σ)) (V ∘ σ) (-L) H := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hmv : rm (P.submatrix σ σ) *ᵥ (V ∘ σ) = (rm P *ᵥ V) ∘ σ := by
    rw [rm_submatrix, submatrix_mulVec_equiv]
    have e : (V ∘ σ) ∘ σ.symm = V := by
      funext x
      simp
    rw [e]
  refine ⟨P.submatrix σ σ, ?_, ?_, ?_, fun i j => h4 (σ i) (σ j), fun i j => ?_, fun i => ?_, ?_⟩
  · rw [transpose_submatrix, h1]
  · rw [submatrix_mul_equiv, h2]
  · have e : -(C.submatrix σ σ) - (-(C.submatrix σ σ))ᵀ = -((C - Cᵀ).submatrix σ σ) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply, submatrix_apply]
      ring
    rw [e, Matrix.mul_neg, Matrix.neg_mul, submatrix_mul_equiv, submatrix_mul_equiv, h3]
    ext i j
    simp
  · have e : (1 - P.submatrix σ σ) i j = (1 - P) (σ i) (σ j) := by
      simp [Matrix.sub_apply, Matrix.one_apply, σ.injective.eq_iff]
    rw [e]
    exact h5 (σ i) (σ j)
  · rw [hmv]
    exact h6 (σ i)
  · rw [hmv]
    have e : V ∘ σ - (rm P *ᵥ V) ∘ σ = (V - rm P *ᵥ V) ∘ σ := rfl
    unfold eff
    rw [e, bf_reindex_neg, sk_reindex_neg]
    have e2 : -L + 1 / 2 * -bf C V V + 1 / 2 * -sk C (rm P *ᵥ V) (V - rm P *ᵥ V) =
        -eff L C V (rm P *ᵥ V) := by
      unfold eff
      ring
    rw [e2, abs_neg]
    exact h7

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- **The splitting (2) is symmetric in the two tags.** -/
theorem close_symm {r : ℝ} {v : Tag κ} {w : Tag κ'} {H : ℕ} (h : Close r v w H) :
    Close r w v H := by
  have h1 := split_reindex h (Equiv.sumComm κ' κ)
  have eC : Matrix.fromBlocks w.C 0 0 (-v.C) =
      -((Matrix.fromBlocks v.C 0 0 (-w.C)).submatrix (Equiv.sumComm κ' κ) (Equiv.sumComm κ' κ)) := by
    ext (a | a) (b | b)
    · show w.C a b = -(-(w.C a b))
      rw [neg_neg]
    · show (0 : ℚ) = -0
      rw [neg_zero]
    · show (0 : ℚ) = -0
      rw [neg_zero]
    · rfl
  have eV : Sum.elim (r • w.θ) (r • v.θ) = Sum.elim (r • v.θ) (r • w.θ) ∘ Equiv.sumComm κ' κ := by
    funext x
    rcases x with a | a <;> rfl
  have eL : r ^ 2 * (w.lam - v.lam) = -(r ^ 2 * (v.lam - w.lam)) := by ring
  unfold Close
  rw [eC, eV, eL]
  exact h1

/-- **Edges persist** under shrinking of the interval. -/
theorem close_scale {r : ℝ} {v : Tag κ} {w : Tag κ'} {H : ℕ} (h : Close r v w H) {c : ℝ}
    (hc : |c| ≤ 1) : Close (c * r) v w H := by
  have h1 := split_scale h hc
  have eV : Sum.elim ((c * r) • v.θ) ((c * r) • w.θ) = c • Sum.elim (r • v.θ) (r • w.θ) := by
    funext x
    rcases x with a | a
    · show (c * r) * v.θ a = c * (r * v.θ a)
      ring
    · show (c * r) * w.θ a = c * (r * w.θ a)
      ring
  have eL : (c * r) ^ 2 * (v.lam - w.lam) = c ^ 2 * (r ^ 2 * (v.lam - w.lam)) := by ring
  unfold Close
  rw [eV, eL]
  exact h1

end Split

/-! ### Walks and the truncated graph distance -/

section Walks

variable {τ : Type*}

/-- Walks of exact length `n`. -/
inductive Walk (R : τ → τ → Prop) : ℕ → τ → τ → Prop
  | nil (a : τ) : Walk R 0 a a
  | cons {n : ℕ} {a b c : τ} : R a b → Walk R n b c → Walk R (n + 1) a c

variable {R R' : τ → τ → Prop}

theorem Walk.append {n m : ℕ} {a b c : τ} (h : Walk R n a b) (h' : Walk R m b c) :
    Walk R (n + m) a c := by
  induction h with
  | nil a => rwa [Nat.zero_add]
  | @cons n a b' c' hab _ ih =>
    have h2 := Walk.cons hab (ih h')
    rwa [Nat.add_right_comm] at h2

theorem Walk.reverse (hR : ∀ a b, R a b → R b a) {n : ℕ} {a b : τ} (h : Walk R n a b) :
    Walk R n b a := by
  induction h with
  | nil a => exact Walk.nil a
  | @cons n a b' c' hab _ ih =>
    exact ih.append (Walk.cons (hR _ _ hab) (Walk.nil a))

theorem Walk.mono (hR : ∀ a b, R a b → R' a b) {n : ℕ} {a b : τ} (h : Walk R n a b) :
    Walk R' n a b := by
  induction h with
  | nil a => exact Walk.nil a
  | cons hab _ ih => exact Walk.cons (hR _ _ hab) ih

/-- A walk as a sequence of vertices. -/
theorem Walk.seq {n : ℕ} {a b : τ} (h : Walk R n a b) :
    ∃ T : ℕ → τ, T 0 = a ∧ T n = b ∧ ∀ e < n, R (T e) (T (e + 1)) := by
  induction h with
  | nil a => exact ⟨fun _ => a, rfl, rfl, fun e he => absurd he (Nat.not_lt_zero e)⟩
  | @cons n a b' c' hab _ ih =>
    obtain ⟨T, h0, hn, hT⟩ := ih
    refine ⟨fun i => if i = 0 then a else T (i - 1), if_pos rfl, ?_, fun e he => ?_⟩
    · show (if n + 1 = 0 then a else T (n + 1 - 1)) = c'
      rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
      exact hn
    · rcases e with _ | e
      · show R (if 0 = 0 then a else T (0 - 1)) (if 0 + 1 = 0 then a else T (0 + 1 - 1))
        rw [if_pos rfl, if_neg (Nat.succ_ne_zero 0), Nat.add_sub_cancel, h0]
        exact hab
      · show R (if e + 1 = 0 then a else T (e + 1 - 1))
          (if e + 1 + 1 = 0 then a else T (e + 1 + 1 - 1))
        rw [if_neg (Nat.succ_ne_zero e), if_neg (Nat.succ_ne_zero (e + 1)), Nat.add_sub_cancel,
          Nat.add_sub_cancel]
        exact hT e (by omega)

/-- The graph distance, truncated: `K + 1` means "farther than `K`". -/
def gd (R : τ → τ → Prop) (K : ℕ) (a b : τ) : ℝ :=
  if h : ∃ n, n ≤ K ∧ Walk R n a b then (Nat.find h : ℝ) else ((K + 1 : ℕ) : ℝ)

variable (K : ℕ)

theorem gd_nonneg (a b : τ) : 0 ≤ gd R K a b := by
  unfold gd
  split_ifs <;> exact Nat.cast_nonneg _

theorem gd_le_top (a b : τ) : gd R K a b ≤ ((K + 1 : ℕ) : ℝ) := by
  unfold gd
  split_ifs with h
  · have h1 := (Nat.find_spec h).1
    exact_mod_cast (h1.trans (Nat.le_succ K))
  · exact le_rfl

theorem gd_le_of_walk {n : ℕ} {a b : τ} (hn : n ≤ K) (h : Walk R n a b) : gd R K a b ≤ n := by
  have hex : ∃ n, n ≤ K ∧ Walk R n a b := ⟨n, hn, h⟩
  unfold gd
  rw [dif_pos hex]
  exact_mod_cast Nat.find_min' hex ⟨hn, h⟩

/-- A distance at most `K` comes from a walk of that length. -/
theorem walk_of_gd_le {a b : τ} {L : ℕ} (hL : L ≤ K) (h : gd R K a b ≤ L) :
    ∃ n, n ≤ L ∧ Walk R n a b := by
  unfold gd at h
  split_ifs at h with hex
  · refine ⟨Nat.find hex, by exact_mod_cast h, (Nat.find_spec hex).2⟩
  · have h1 : (K + 1 : ℕ) ≤ L := by exact_mod_cast h
    omega

theorem gd_self (a : τ) : gd R K a a = 0 :=
  le_antisymm (by
    have h := gd_le_of_walk K (Nat.zero_le K) (Walk.nil (R := R) a)
    rwa [Nat.cast_zero] at h) (gd_nonneg K a a)

theorem gd_symm (hR : ∀ a b, R a b → R b a) (a b : τ) : gd R K a b = gd R K b a := by
  have key : ∀ a b : τ, gd R K a b ≤ gd R K b a := by
    intro a b
    by_cases hex : ∃ n, n ≤ K ∧ Walk R n b a
    · have h1 := gd_le_of_walk K (Nat.find_spec hex).1 ((Nat.find_spec hex).2.reverse hR)
      have h2 : gd R K b a = (Nat.find hex : ℝ) := by
        unfold gd
        rw [dif_pos hex]
      rw [h2]
      exact h1
    · have h2 : gd R K b a = ((K + 1 : ℕ) : ℝ) := by
        unfold gd
        rw [dif_neg hex]
      rw [h2]
      exact gd_le_top K a b
  exact le_antisymm (key a b) (key b a)

theorem gd_tri (a b c : τ) : gd R K a c ≤ gd R K a b + gd R K b c := by
  have hnn1 := gd_nonneg (R := R) K a b
  have hnn2 := gd_nonneg (R := R) K b c
  have htop := gd_le_top (R := R) K a c
  by_cases h1 : ∃ n, n ≤ K ∧ Walk R n a b
  · by_cases h2 : ∃ n, n ≤ K ∧ Walk R n b c
    · have e1 : gd R K a b = (Nat.find h1 : ℝ) := by unfold gd; rw [dif_pos h1]
      have e2 : gd R K b c = (Nat.find h2 : ℝ) := by unfold gd; rw [dif_pos h2]
      rw [e1, e2]
      by_cases h3 : Nat.find h1 + Nat.find h2 ≤ K
      · have h4 := gd_le_of_walk K h3 ((Nat.find_spec h1).2.append (Nat.find_spec h2).2)
        rw [Nat.cast_add] at h4
        exact h4
      · have h5 : ((K + 1 : ℕ) : ℝ) ≤ (Nat.find h1 : ℝ) + (Nat.find h2 : ℝ) := by
          have h6 : K + 1 ≤ Nat.find h1 + Nat.find h2 := by omega
          exact_mod_cast h6
        linarith
    · have e2 : gd R K b c = ((K + 1 : ℕ) : ℝ) := by unfold gd; rw [dif_neg h2]
      rw [e2]
      linarith
  · have e1 : gd R K a b = ((K + 1 : ℕ) : ℝ) := by unfold gd; rw [dif_neg h1]
    rw [e1]
    linarith

/-- More edges, smaller distances. -/
theorem gd_anti (hR : ∀ a b, R a b → R' a b) (a b : τ) : gd R' K a b ≤ gd R K a b := by
  by_cases hex : ∃ n, n ≤ K ∧ Walk R n a b
  · have e : gd R K a b = (Nat.find hex : ℝ) := by unfold gd; rw [dif_pos hex]
    rw [e]
    exact gd_le_of_walk K (Nat.find_spec hex).1 ((Nat.find_spec hex).2.mono hR)
  · have e : gd R K a b = ((K + 1 : ℕ) : ℝ) := by unfold gd; rw [dif_neg hex]
    rw [e]
    exact gd_le_top K a b

end Walks

/-! ### The ambient graph of curvature tags -/

/-- Ambient tags of all dimensions. -/
abbrev TagT := Σ m : ℕ, Tag (Fin m)

/-- The fixed basic bounds: dimension at most `dmax`, curvature entries at most `H`. -/
def Basic (dmax H : ℕ) (a : TagT) : Prop := a.1 ≤ dmax ∧ ∀ i j, |((a.2.C i j : ℚ) : ℝ)| ≤ H

/-- An edge at interval length `r`: both tags basic, difference data satisfying (2) at `H`. -/
def Edge (r : ℝ) (dmax H : ℕ) (a b : TagT) : Prop :=
  Basic dmax H a ∧ Basic dmax H b ∧ Close r a.2 b.2 H

theorem edge_symm {r : ℝ} {dmax H : ℕ} (a b : TagT) (h : Edge r dmax H a b) :
    Edge r dmax H b a :=
  ⟨h.2.1, h.1, close_symm h.2.2⟩

theorem edge_scale {r c : ℝ} (hc : |c| ≤ 1) {dmax H : ℕ} (a b : TagT) (h : Edge r dmax H a b) :
    Edge (c * r) dmax H a b :=
  ⟨h.1, h.2.1, close_scale h.2.2 hc⟩

/-- The distance `d_s` at absolute depth `s`, interval length `len s`, truncated at `K`. -/
def dist (len : ℤ → ℝ) (dmax H K : ℕ) (s : ℤ) (a b : TagT) : ℝ :=
  gd (Edge (len s) dmax H) K a b

/-- **The distance satisfies every axiom used by Lemmas 6.3 and 6.4.**  The interval lengths
shrink with depth (`len t = c · len s` with `|c| ≤ 1` for `s ≤ t`). -/
theorem dist_axioms (len : ℤ → ℝ) (hlen : ∀ s t, s ≤ t → ∃ c : ℝ, |c| ≤ 1 ∧ len t = c * len s)
    (dmax H K : ℕ) :
    (∀ s a b, 0 ≤ dist len dmax H K s a b) ∧ (∀ s a, dist len dmax H K s a a = 0) ∧
      (∀ s a b, dist len dmax H K s a b = dist len dmax H K s b a) ∧
      (∀ s a b c, dist len dmax H K s a c ≤ dist len dmax H K s a b + dist len dmax H K s b c) ∧
      (∀ s t a b, s ≤ t → dist len dmax H K t a b ≤ dist len dmax H K s a b) := by
  refine ⟨fun s a b => gd_nonneg K a b, fun s a => gd_self K a,
    fun s a b => gd_symm K edge_symm a b, fun s a b c => gd_tri K a b c, fun s t a b hst => ?_⟩
  obtain ⟨c, hc, he⟩ := hlen s t hst
  unfold dist
  rw [he]
  exact gd_anti K (edge_scale hc) a b

/-- `pathH` is monotone in the length. -/
theorem pathH_mono {L L' : ℕ} (h : L ≤ L') (N H : ℕ) : pathH L N H ≤ pathH L' N H := by
  show L * _ + _ + _ + _ ≤ L' * _ + _ + _ + _
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ h) _) _) _

/-- **Lemma 6.2, in the form used in Section 6.**  Two basic tags at distance at most
`L ≤ K` at depth `s` satisfy (2), in their own endpoint coordinates, at height
`pathH L ((L + 2) dmax) H`.  Its logarithm is polynomial by `TagPath.log_pathH`. -/
theorem endpoints_of_dist (len : ℤ → ℝ) {dmax H K L : ℕ} (hH : 1 ≤ H) (hL : L ≤ K) (s : ℤ)
    {a b : TagT} (ha : Basic dmax H a)
    (h : dist len dmax H K s a b ≤ L) :
    Close (len s) a.2 b.2 (pathH L ((L + 2) * dmax) H) := by
  obtain ⟨n, hnL, hw⟩ := walk_of_gd_le K hL h
  obtain ⟨T, h0, hn, hT⟩ := hw.seq
  -- every tag on the walk is basic
  have hbasic : ∀ i ≤ n, Basic dmax H (T i) := by
    intro i hi
    rcases i with _ | i
    · rw [h0]
      exact ha
    · exact (hT i (by omega)).2.1
  have hN : Fintype.card (J (fun i => Fin (T i).1) n) ≤ (L + 2) * dmax := by
    rw [Fintype.card_sigma]
    calc ∑ i : Fin (n + 1), Fintype.card (Fin (T i).1)
        ≤ ∑ _i : Fin (n + 1), dmax := sum_le_sum fun i _ => by
          rw [Fintype.card_fin]
          exact (hbasic i (Nat.lt_succ_iff.mp i.isLt)).1
      _ = (n + 1) * dmax := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ (L + 2) * dmax := Nat.mul_le_mul_right _ (by omega)
  have hN' : Fintype.card (Fin (T 0).1 ⊕ Fin (T n).1) ≤ (L + 2) * dmax := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 := (hbasic 0 (Nat.zero_le n)).1
    have h2 := (hbasic n le_rfl).1
    calc (T 0).1 + (T n).1 ≤ 2 * dmax := by omega
      _ ≤ (L + 2) * dmax := Nat.mul_le_mul_right _ (by omega)
  have hc := path_endpoints (κ := fun i => Fin (T i).1) (fun i => (T i).2) (len s) n
    ((L + 2) * dmax) H hH hN hN' (fun i hi => (hbasic i hi).2) (fun e he => (hT e he).2.2)
  have hc' : Close (len s) (T 0).2 (T n).2 (pathH L ((L + 2) * dmax) H) := by
    obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := hc
    have hmono := pathH_mono hnL ((L + 2) * dmax) H
    refine ⟨P, h1, h2, h3, fun i j => (h4 i j).mono hmono, fun i j => (h5 i j).mono hmono,
      fun i => (h6 i).trans ?_, h7.trans ?_⟩ <;> exact_mod_cast hmono
  rw [← h0, ← hn]
  exact hc'

end

end OpenAI086.Manuscript.TagGraph

#print axioms OpenAI086.Manuscript.TagGraph.dist_axioms
#print axioms OpenAI086.Manuscript.TagGraph.endpoints_of_dist
