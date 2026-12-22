import OpenAI086.Manuscript.Lemma63Budget

/-!
# Lemma 6.3 of the manuscript, probabilistic part (p. 43)

Everything takes place on finite weighted sample spaces, so no abstract probability is used.

* `wt d` is the law of a geometric delay truncated to `[0,d]`.
* `marked_prob`: a fixed situation is marked with probability at least `1/64`
  (raise the delay of a canonical winner by five).
* `rounds_fail`: `r` independent rounds all fail with probability at most `(63/64)^r`.
* `ch_image`: a path meets at most (number of changes)+1 different situations.
* `vertex_fail`, `path_fail`: the union bound along one spatial path.
* `epsD_small`: the resulting bound tends to zero with `D`, for `d₀ ≥ 1000 log (2D)`.
* `exists_good_arrays`: averaging over the root gives fixed arrays with small failure set.
* `first_failure_length`: disjoint first-failure cells have small total length.
-/

namespace OpenAI086.Manuscript.Mask

open Finset
open scoped Classical

noncomputable section

/-! ### Weighted finite probability -/

section Weighted

variable {α β ι : Type*}

/-- Weight of an event. -/
def pr (Om : Finset α) (W : α → ℝ) (E : α → Prop) : ℝ := ∑ x ∈ Om.filter E, W x

theorem pr_mono {Om : Finset α} {W : α → ℝ} (hW : ∀ x ∈ Om, 0 ≤ W x) {E F : α → Prop}
    (h : ∀ x ∈ Om, E x → F x) : pr Om W E ≤ pr Om W F := by
  unfold pr
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1, h x h1 h2⟩
  · exact hW x (mem_filter.mp hx).1

theorem pr_union {Om : Finset α} {W : α → ℝ} (hW : ∀ x ∈ Om, 0 ≤ W x) (I : Finset ι)
    (E : ι → α → Prop) : pr Om W (fun x => ∃ i ∈ I, E i x) ≤ ∑ i ∈ I, pr Om W (E i) := by
  have h1 : ∀ F : α → Prop, pr Om W F = ∑ x ∈ Om, if F x then W x else 0 := fun F => by
    unfold pr
    exact sum_filter F W
  have h2 : ∑ i ∈ I, pr Om W (E i) = ∑ x ∈ Om, ∑ i ∈ I, if E i x then W x else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => h1 (E i)
  rw [h1, h2]
  refine sum_le_sum fun x hx => ?_
  have hnn : ∀ i ∈ I, (0 : ℝ) ≤ if E i x then W x else 0 := by
    intro i _
    split_ifs
    · exact hW x hx
    · exact le_rfl
  by_cases h : ∃ i ∈ I, E i x
  · rw [if_pos h]
    obtain ⟨i, hi, hE⟩ := h
    have h3 := single_le_sum (f := fun i => if E i x then W x else 0) hnn hi
    have h4 : (if E i x then W x else 0) = W x := if_pos hE
    calc W x = (if E i x then W x else 0) := h4.symm
      _ ≤ _ := h3
  · rw [if_neg h]
    exact sum_nonneg hnn

theorem pr_compl {Om : Finset α} {W : α → ℝ} (h1 : ∑ x ∈ Om, W x = 1) (E : α → Prop) :
    pr Om W (fun x => ¬ E x) = 1 - pr Om W E := by
  have h := sum_filter_add_sum_filter_not Om E W
  unfold pr
  linarith

/-- Fubini for an event whose slices are all small. -/
theorem pr_prod_le {Om : Finset α} {Om' : Finset β} {W : α → ℝ} {W' : β → ℝ} {e : ℝ}
    (hW : ∀ x ∈ Om, 0 ≤ W x) (h1 : ∑ x ∈ Om, W x = 1) (B : α → β → Prop)
    (h : ∀ x ∈ Om, pr Om' W' (B x) ≤ e) :
    pr (Om ×ˢ Om') (fun z => W z.1 * W' z.2) (fun z => B z.1 z.2) ≤ e := by
  have e1 : pr (Om ×ˢ Om') (fun z => W z.1 * W' z.2) (fun z => B z.1 z.2) =
      ∑ x ∈ Om, W x * pr Om' W' (B x) := by
    unfold pr
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    show (if B x y then W x * W' y else 0) = W x * (if B x y then W' y else 0)
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [e1]
  calc ∑ x ∈ Om, W x * pr Om' W' (B x) ≤ ∑ x ∈ Om, W x * e :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (hW x hx)
    _ = e := by rw [← sum_mul, h1, one_mul]

/-- An event of the first factor has its own weight. -/
theorem pr_prod_fst {Om : Finset α} {Om' : Finset β} {W : α → ℝ} {W' : β → ℝ}
    (h1 : ∑ y ∈ Om', W' y = 1) (A : α → Prop) :
    pr (Om ×ˢ Om') (fun z => W z.1 * W' z.2) (fun z => A z.1) = pr Om W A := by
  unfold pr
  rw [sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  show ∑ y ∈ Om', (if A x then W x * W' y else 0) = if A x then W x else 0
  split_ifs
  · rw [← mul_sum, h1, mul_one]
  · exact sum_const_zero

end Weighted

/-! ### Truncated geometric delays -/

section Delays

/-- Law of `min(G,d)` for a geometric `G` with `P(G ≥ n) = 2^{-n}`. -/
def wt (d n : ℕ) : ℝ := if n < d then (1 / 2 : ℝ) ^ (n + 1) else (1 / 2 : ℝ) ^ d

theorem wt_pos (d n : ℕ) : 0 < wt d n := by
  unfold wt
  split_ifs <;> positivity

theorem half_sum (m : ℕ) : ∑ n ∈ range m, (1 / 2 : ℝ) ^ (n + 1) = 1 - (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => rw [range_zero, sum_empty, pow_zero, sub_self]
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

theorem wt_sum_below {d m : ℕ} (h : m ≤ d) :
    ∑ n ∈ range m, wt d n = 1 - (1 / 2 : ℝ) ^ m := by
  rw [← half_sum m]
  refine sum_congr rfl fun n hn => ?_
  unfold wt
  exact if_pos (lt_of_lt_of_le (mem_range.mp hn) h)

theorem wt_sum (d : ℕ) : ∑ n ∈ range (d + 1), wt d n = 1 := by
  have h : wt d d = (1 / 2 : ℝ) ^ d := if_neg (lt_irrefl d)
  rw [sum_range_succ, wt_sum_below le_rfl, h]
  ring

/-- `P(delay ≥ m) = 2^{-m}` for `m ≤ d`. -/
theorem wt_tail {d m : ℕ} (h : m ≤ d) :
    ∑ n ∈ (range (d + 1)).filter (fun n => m ≤ n), wt d n = (1 / 2 : ℝ) ^ m := by
  have h1 := sum_filter_add_sum_filter_not (range (d + 1)) (fun n => m ≤ n) (wt d)
  have h2 : (range (d + 1)).filter (fun n => ¬ m ≤ n) = range m := by
    ext n
    simp only [mem_filter, mem_range]
    omega
  rw [h2, wt_sum_below h, wt_sum] at h1
  linarith

/-- Raising a delay by five costs a factor at most `2^5`. -/
theorem wt_raise {d n : ℕ} (h : n + 5 ≤ d) : wt d n / 32 ≤ wt d (n + 5) := by
  have h1 : wt d n = (1 / 2 : ℝ) ^ (n + 1) := if_pos (by omega)
  have hp : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  rcases Nat.lt_or_ge (n + 5) d with h2 | h2
  · have h3 : wt d (n + 5) = (1 / 2 : ℝ) ^ (n + 5 + 1) := if_pos h2
    have h4 : (1 / 2 : ℝ) ^ (n + 5 + 1) = (1 / 2) ^ (n + 1) / 32 := by ring
    rw [h1, h3, h4]
  · have h3 : wt d (n + 5) = (1 / 2 : ℝ) ^ d := if_neg (by omega)
    have h5 : d = n + 1 + 4 := by omega
    have h4 : (1 / 2 : ℝ) ^ (n + 1 + 4) = (1 / 2) ^ (n + 1) / 16 := by ring
    rw [h1, h3, h5, h4]
    linarith

variable {V : Type*} [Fintype V]

/-- All delay arrays of one round. -/
def Om1 (V : Type*) [Fintype V] (d : ℕ) : Finset (V → ℕ) :=
  Fintype.piFinset fun _ => range (d + 1)

/-- Independent delays. -/
def W1 (d : ℕ) (x : V → ℕ) : ℝ := ∏ v, wt d (x v)

theorem W1_nonneg (d : ℕ) (x : V → ℕ) : 0 ≤ W1 d x :=
  prod_nonneg fun v _ => (wt_pos d (x v)).le

theorem W1_sum (d : ℕ) : ∑ x ∈ Om1 V d, W1 d x = 1 := by
  have h : ∏ _v : V, ∑ n ∈ range (d + 1), wt d n =
      ∑ x ∈ Fintype.piFinset (fun _ : V => range (d + 1)), ∏ v, wt d (x v) := prod_univ_sum _ _
  unfold Om1 W1
  rw [← h]
  exact prod_eq_one fun _ _ => wt_sum d

theorem le_of_mem_Om1 {d : ℕ} {x : V → ℕ} (hx : x ∈ Om1 V d) (v : V) : x v ≤ d := by
  have h := mem_range.mp (Fintype.mem_piFinset.mp hx v)
  omega

/-- Marginal tail of one coordinate. -/
theorem tail_prob {d m : ℕ} (h : m ≤ d) (v : V) :
    pr (Om1 V d) (W1 d) (fun x => m ≤ x v) = (1 / 2 : ℝ) ^ m := by
  have e : (Om1 V d).filter (fun x => m ≤ x v) =
      Fintype.piFinset fun u : V =>
        if u = v then (range (d + 1)).filter (fun n => m ≤ n) else range (d + 1) := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ u
      have h3 := Fintype.mem_piFinset.mp h1 u
      by_cases hu : u = v
      · rw [if_pos hu]
        rw [hu] at h3 ⊢
        exact mem_filter.mpr ⟨h3, h2⟩
      · rw [if_neg hu]
        exact h3
    · intro h1
      refine ⟨Fintype.mem_piFinset.mpr fun u => ?_, ?_⟩
      · have h2 := h1 u
        by_cases hu : u = v
        · rw [if_pos hu] at h2
          exact (mem_filter.mp h2).1
        · rw [if_neg hu] at h2
          exact h2
      · have h2 := h1 v
        rw [if_pos rfl] at h2
        exact (mem_filter.mp h2).2
  have h2 : ∏ u : V, ∑ n ∈ (if u = v then (range (d + 1)).filter (fun n => m ≤ n)
        else range (d + 1)), wt d n =
      ∑ x ∈ Fintype.piFinset (fun u : V => if u = v then
        (range (d + 1)).filter (fun n => m ≤ n) else range (d + 1)), ∏ u, wt d (x u) :=
    prod_univ_sum _ _
  unfold pr W1
  rw [e, ← h2, prod_eq_single v]
  · rw [if_pos rfl]
    exact wt_tail h
  · intro u _ hu
    rw [if_neg hu]
    exact wt_sum d
  · intro hv
    exact absurd (mem_univ v) hv

/-! ### One round -/

variable {κ : Type*} (io : κ → V) (Q : Finset κ) (c : κ → ℤ)

/-- The round `x` is marked for competitors `Q` (sent to vertices by `io`) and penalties `c`. -/
def Marked (x : V → ℕ) : Prop :=
  ∃ i ∈ Q, ∀ j ∈ Q, j ≠ i → (x (io j) : ℤ) - c j ≤ (x (io i) : ℤ) - c i - 5

variable {Q}

/-- The canonical winner. -/
def top (hQ : Q.Nonempty) (x : V → ℕ) : κ :=
  (exists_max_image Q (fun i => (x (io i) : ℤ) - c i) hQ).choose

theorem top_spec (hQ : Q.Nonempty) (x : V → ℕ) : top io c hQ x ∈ Q ∧
    ∀ j ∈ Q, (x (io j) : ℤ) - c j ≤ (x (io (top io c hQ x)) : ℤ) - c (top io c hQ x) :=
  (exists_max_image Q (fun i => (x (io i) : ℤ) - c i) hQ).choose_spec

/-- Raise the delay of the canonical winner by five. -/
def raise (hQ : Q.Nonempty) (x : V → ℕ) : V → ℕ :=
  Function.update x (io (top io c hQ x)) (x (io (top io c hQ x)) + 5)

theorem raise_gap (hio : Set.InjOn io Q) (hQ : Q.Nonempty) (x : V → ℕ) :
    ∀ j ∈ Q, j ≠ top io c hQ x → (raise io c hQ x (io j) : ℤ) - c j ≤
      (raise io c hQ x (io (top io c hQ x)) : ℤ) - c (top io c hQ x) - 5 := by
  intro j hj hne
  obtain ⟨h1, h2⟩ := top_spec io c hQ x
  have h3 : io j ≠ io (top io c hQ x) := fun h => hne (hio hj h1 h)
  have e1 : raise io c hQ x (io j) = x (io j) := Function.update_of_ne h3 _ _
  have e2 : raise io c hQ x (io (top io c hQ x)) = x (io (top io c hQ x)) + 5 :=
    Function.update_self _ _ _
  have h4 := h2 j hj
  rw [e1, e2]
  push_cast
  linarith

theorem raise_inj (hio : Set.InjOn io Q) (hQ : Q.Nonempty) :
    Function.Injective (raise io c hQ) := by
  intro x y hxy
  have h1 := raise_gap io c hio hQ x
  have h2 := raise_gap io c hio hQ y
  have hx := (top_spec io c hQ x).1
  have hy := (top_spec io c hQ y).1
  have e : top io c hQ x = top io c hQ y := by
    by_contra hne
    have h3 := h1 _ hy (fun h => hne h.symm)
    have h4 := h2 _ hx hne
    rw [hxy] at h3
    linarith
  funext v
  have h5 := congrFun hxy v
  unfold raise at h5
  rw [← e] at h5
  by_cases hv : v = io (top io c hQ x)
  · subst hv
    rw [Function.update_self, Function.update_self] at h5
    omega
  · rw [Function.update_of_ne hv, Function.update_of_ne hv] at h5
    exact h5

theorem raise_weight (hQ : Q.Nonempty) {d : ℕ} {x : V → ℕ}
    (hx : x (io (top io c hQ x)) + 5 ≤ d) : W1 d x / 32 ≤ W1 d (raise io c hQ x) := by
  set v := io (top io c hQ x) with hv
  have e1 : W1 d x = wt d (x v) * ∏ u ∈ univ.erase v, wt d (x u) :=
    (mul_prod_erase univ (fun u => wt d (x u)) (mem_univ v)).symm
  have e2 : W1 d (raise io c hQ x) =
      wt d (x v + 5) * ∏ u ∈ univ.erase v, wt d (x u) := by
    have h := (mul_prod_erase univ (fun u => wt d (raise io c hQ x u)) (mem_univ v)).symm
    have h1 : raise io c hQ x v = x v + 5 := Function.update_self _ _ _
    have h2 : ∏ u ∈ univ.erase v, wt d (raise io c hQ x u) =
        ∏ u ∈ univ.erase v, wt d (x u) := by
      refine prod_congr rfl fun u hu => ?_
      have h3 : raise io c hQ x u = x u := Function.update_of_ne (ne_of_mem_erase hu) _ _
      rw [h3]
    have h4 : W1 d (raise io c hQ x) = wt d (raise io c hQ x v) *
      ∏ u ∈ univ.erase v, wt d (raise io c hQ x u) := h
    rw [h4, h1, h2]
  have h1 : 0 ≤ ∏ u ∈ univ.erase v, wt d (x u) := prod_nonneg fun u _ => (wt_pos d (x u)).le
  have h2 := mul_le_mul_of_nonneg_right (wt_raise hx) h1
  rw [e1, e2]
  linarith

/-- **A fixed situation is marked with probability at least `1/64`.** -/
theorem marked_prob (hio : Set.InjOn io Q) (hQ : Q.Nonempty) {d : ℕ} (hd : 4 ≤ d)
    (hsmall : (Q.card : ℝ) * (1 / 2 : ℝ) ^ (d - 4) ≤ 1 / 2) :
    1 / 64 ≤ pr (Om1 V d) (W1 d) (Marked io Q c) := by
  have hW : ∀ x ∈ Om1 V d, 0 ≤ W1 d x := fun x _ => W1_nonneg d x
  let Good : (V → ℕ) → Prop := fun x => x (io (top io c hQ x)) + 5 ≤ d
  -- a bad outcome has a large delay at one competitor
  have hbad : pr (Om1 V d) (W1 d) (fun x => ¬ Good x) ≤ 1 / 2 := by
    have h1 : pr (Om1 V d) (W1 d) (fun x => ¬ Good x) ≤
        pr (Om1 V d) (W1 d) (fun x => ∃ i ∈ Q, d - 4 ≤ x (io i)) := by
      refine pr_mono hW fun x _ hx => ⟨top io c hQ x, (top_spec io c hQ x).1, ?_⟩
      have h2 : ¬ x (io (top io c hQ x)) + 5 ≤ d := hx
      omega
    have h2 := pr_union hW Q (fun i (x : V → ℕ) => d - 4 ≤ x (io i))
    have h3 : ∑ i ∈ Q, pr (Om1 V d) (W1 d) (fun x => d - 4 ≤ x (io i)) =
        (Q.card : ℝ) * (1 / 2 : ℝ) ^ (d - 4) := by
      rw [sum_congr rfl fun i _ => tail_prob (Nat.sub_le d 4) (io i), sum_const, nsmul_eq_mul]
    rw [h3] at h2
    linarith
  have hgood : 1 / 2 ≤ pr (Om1 V d) (W1 d) Good := by
    have h := pr_compl (W1_sum (V := V) d) Good
    linarith
  -- the raised outcomes are marked and distinct
  have himg : ((Om1 V d).filter Good).image (raise io c hQ) ⊆
      (Om1 V d).filter (Marked io Q c) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun u => mem_range.mpr ?_,
      top io c hQ x, (top_spec io c hQ x).1, raise_gap io c hio hQ x⟩
    have h3 := le_of_mem_Om1 h1 u
    have h4 : x (io (top io c hQ x)) + 5 ≤ d := h2
    by_cases hu : u = io (top io c hQ x)
    · have e : raise io c hQ x u = x (io (top io c hQ x)) + 5 := by
        rw [hu]
        exact Function.update_self _ _ _
      omega
    · have e : raise io c hQ x u = x u := Function.update_of_ne hu _ _
      omega
  have h1 : pr (Om1 V d) (W1 d) Good / 32 ≤
      ∑ x ∈ (Om1 V d).filter Good, W1 d (raise io c hQ x) := by
    unfold pr
    rw [sum_div]
    exact sum_le_sum fun x hx => raise_weight io c hQ (mem_filter.mp hx).2
  have h2 : ∑ y ∈ ((Om1 V d).filter Good).image (raise io c hQ), W1 d y =
      ∑ x ∈ (Om1 V d).filter Good, W1 d (raise io c hQ x) :=
    sum_image fun x _ y _ h => raise_inj io c hio hQ h
  have h3 : ∑ y ∈ ((Om1 V d).filter Good).image (raise io c hQ), W1 d y ≤
      pr (Om1 V d) (W1 d) (Marked io Q c) :=
    sum_le_sum_of_subset_of_nonneg himg fun y _ _ => W1_nonneg d y
  linarith

/-! ### Independent rounds -/

/-- `r` independent rounds. -/
def Omr (V : Type*) [Fintype V] (r d : ℕ) : Finset (Fin r → V → ℕ) :=
  Fintype.piFinset fun _ => Om1 V d

def Wr {r : ℕ} (d : ℕ) (X : Fin r → V → ℕ) : ℝ := ∏ ρ, W1 d (X ρ)

theorem Wr_nonneg {r : ℕ} (d : ℕ) (X : Fin r → V → ℕ) : 0 ≤ Wr d X :=
  prod_nonneg fun ρ _ => W1_nonneg d (X ρ)

theorem Wr_sum (r d : ℕ) : ∑ X ∈ Omr V r d, Wr d X = 1 := by
  have h : ∏ _ρ : Fin r, ∑ x ∈ Om1 V d, W1 d x =
      ∑ X ∈ Fintype.piFinset (fun _ : Fin r => Om1 V d), ∏ ρ, W1 d (X ρ) := prod_univ_sum _ _
  unfold Omr Wr
  rw [← h]
  exact prod_eq_one fun _ _ => W1_sum d

/-- **All `r` rounds fail with probability at most `(63/64)^r`.** -/
theorem rounds_fail (hio : Set.InjOn io Q) (hQ : Q.Nonempty) {d : ℕ} (hd : 4 ≤ d)
    (hsmall : (Q.card : ℝ) * (1 / 2 : ℝ) ^ (d - 4) ≤ 1 / 2) (r : ℕ) :
    pr (Omr V r d) (Wr d) (fun X => ∀ ρ, ¬ Marked io Q c (X ρ)) ≤ (63 / 64 : ℝ) ^ r := by
  have e : (Omr V r d).filter (fun X => ∀ ρ, ¬ Marked io Q c (X ρ)) =
      Fintype.piFinset fun _ : Fin r => (Om1 V d).filter fun x => ¬ Marked io Q c x := by
    ext X
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ ρ
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp h1 ρ, h2 ρ⟩
    · intro h
      exact ⟨Fintype.mem_piFinset.mpr fun ρ => (mem_filter.mp (h ρ)).1,
        fun ρ => (mem_filter.mp (h ρ)).2⟩
  have h2 : ∏ _ρ : Fin r, ∑ x ∈ (Om1 V d).filter (fun x => ¬ Marked io Q c x), W1 d x =
      ∑ X ∈ Fintype.piFinset (fun _ : Fin r => (Om1 V d).filter fun x => ¬ Marked io Q c x),
        ∏ ρ, W1 d (X ρ) := prod_univ_sum _ _
  have h3 : pr (Omr V r d) (Wr d) (fun X => ∀ ρ, ¬ Marked io Q c (X ρ)) =
      (pr (Om1 V d) (W1 d) fun x => ¬ Marked io Q c x) ^ r := by
    unfold pr Wr
    rw [e, ← h2, prod_const, card_univ, Fintype.card_fin]
  have h4 := marked_prob io c hio hQ hd hsmall
  have h5 := pr_compl (W1_sum (V := V) d) (Marked io Q c)
  have h6 : 0 ≤ pr (Om1 V d) (W1 d) fun x => ¬ Marked io Q c x :=
    sum_nonneg fun x _ => W1_nonneg d x
  rw [h3]
  exact pow_le_pow_left₀ h6 (by linarith) r

end Delays

/-! ### Counting situations -/

section Situations

variable {α β : Type*}

/-- A path meets at most (number of changes) + 1 values. -/
theorem ch_image (F : ℕ → α) (b : ℕ) : ((range (b + 1)).image F).card ≤ ch F 0 b + 1 := by
  induction b with
  | zero =>
    refine card_image_le.trans ?_
    rw [card_range]
    omega
  | succ b ih =>
    have h1 := ch_split F (Nat.zero_le b) (Nat.le_succ b)
    have h1' : ch F 0 (b + 1) = ch F 0 b + ch F b (b + 1) := h1
    rw [range_add_one, image_insert]
    by_cases h : F b = F (b + 1)
    · have h2 : F (b + 1) ∈ (range (b + 1)).image F :=
        mem_image.mpr ⟨b, mem_range.mpr (Nat.lt_succ_self b), h⟩
      rw [insert_eq_of_mem h2]
      omega
    · have h3 : ch F b (b + 1) ≠ 0 := fun h0 =>
        h (no_change h0 le_rfl (Nat.lt_succ_self b))
      have h4 := card_insert_le (F (b + 1)) ((range (b + 1)).image F)
      omega

/-- A function of the data changes no more often than the data. -/
theorem ch_comp (g : α → β) (F : ℕ → α) (a b : ℕ) : ch (fun s => g (F s)) a b ≤ ch F a b := by
  unfold ch
  refine card_le_card fun s hs => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨h1, fun h => h2 (congrArg g h)⟩

theorem pickFirst_none {W : ℕ → ℤ → ℕ → Prop} (h : pickFirst W = none) (ρ : ℕ) (g : ℤ)
    (w : ℕ) : ¬ W ρ g w := by
  intro hW
  have hex : ∃ ρ, ∃ g w, W ρ g w := ⟨ρ, g, w, hW⟩
  unfold pickFirst at h
  rw [dif_pos hex] at h
  exact Option.some_ne_none _ h

end Situations

/-! ### Random arrays on a path -/

section Path

variable {τ V : Type*} [Fintype V] (p : PathData τ) (io : ℕ → V)

/-- Read one array through the identification `io` of admission indices with vertices. -/
def arr (d : ℕ) (x : Fin d → V → ℕ) (ρ i : ℕ) : ℕ :=
  if h : ρ < d then min (x ⟨ρ, h⟩ (io i)) d else 0

theorem arr_le (d : ℕ) (x : Fin d → V → ℕ) (ρ i : ℕ) : arr io d x ρ i ≤ d := by
  unfold arr
  split_ifs
  · exact min_le_right _ _
  · exact Nat.zero_le _

theorem arr_eq {d : ℕ} {x : Fin d → V → ℕ} (hx : x ∈ Omr V d d) (ρ : Fin d) (i : ℕ) :
    arr io d x ρ i = x ρ (io i) := by
  have h := le_of_mem_Om1 (Fintype.mem_piFinset.mp hx ρ) (io i)
  unfold arr
  rw [dif_pos ρ.isLt]
  exact min_eq_left h

/-- The path data with the random primary array `x` and high array `y`. -/
def withD (x y : Fin p.d0 → V → ℕ) : PathData τ :=
  { p with
    D := arr io p.d0 x
    D_le := arr_le io p.d0 x
    E := arr io p.d0 y
    E_le := arr_le io p.d0 y }

/-- Primary data, cohorts, ball logarithms and high metrics do not see the high arrays. -/
theorem prim_indep (x y y' : Fin p.d0 → V → ℕ) (v : ℕ) (s0 : ℤ) :
    prim (withD p io x y) v s0 = prim (withD p io x y') v s0 := rfl

variable (v : ℕ) (s0 : ℤ)

/-- The primary, cohort and ball data, as a function of the primary arrays only. -/
def low (x : Fin p.d0 → V → ℕ) (n : ℕ) : (Option (ℕ × ℤ × ℕ) × ℕ) × (ℕ × ℕ) :=
  let q := withD p io x x
  ((prim q v s0 n, coh q v s0 n), selL q v s0 n)

theorem low_eq (x y : Fin p.d0 → V → ℕ) (n : ℕ) :
    low p io v s0 x n = ((prim (withD p io x y) v s0 n, coh (withD p io x y) v s0 n),
      selL (withD p io x y) v s0 n) := rfl

/-- Primary penalty. -/
def pen1 (n i : ℕ) : ℤ := ⌊p.d (s0 + n) (p.tag i) (p.tag v) / p.b1⌋

/-- The primary penalty capped at `d₀ + 5`. -/
def cap1 (n i : ℕ) : ℕ := min (pen1 p v s0 n i).toNat (p.d0 + 5)

/-- High penalty in a frozen context. -/
def pen2 (x : Fin p.d0 → V → ℕ) (t : (Option (ℕ × ℤ × ℕ) × ℕ) × (ℕ × ℕ)) (i : ℕ) : ℤ :=
  ⌊dm (withD p io x x) (ctx t.1.1 t.1.2 0) (t.2.1 + 1) (p.tag i) (p.tag v) / p.b2⌋

/-- One primary situation: list size and capped penalties of the first `Dm` vertices. -/
def sit (Dm n : ℕ) : ℕ × (ℕ → ℕ) :=
  (p.size (s0 + n), fun i => if i ∈ Icc 1 Dm then cap1 p v s0 n i else 0)

variable {p io v s0}

theorem pen1_nonneg (n i : ℕ) : 0 ≤ pen1 p v s0 n i :=
  Int.floor_nonneg.mpr (div_nonneg (p.d_nonneg _ _ _) b1_pos.le)

theorem pen1_self (n : ℕ) : pen1 p v s0 n v = 0 := by
  unfold pen1
  rw [p.d_self, zero_div, Int.floor_zero]

/-- The number of primary situations on a path. -/
theorem sit_count {Dm : ℕ} (hD : ∀ s, p.size s ≤ Dm) (b : ℕ) :
    ((range (b + 1)).image (sit p v s0 Dm)).card ≤ (Dm + 1) * (Dm + p.d0 + 5) + 1 := by
  -- monotone coordinates: the size, and `d₀ + 5` minus the capped penalties
  let k : ℕ → ℕ → ℕ := fun i n =>
    if i = 0 then p.size (s0 + n) else p.d0 + 5 - cap1 p v s0 n i
  have hstep : ∀ n : ℕ, s0 + (n : ℤ) ≤ s0 + ((n + 1 : ℕ) : ℤ) := fun n => by
    push_cast
    linarith
  have hcap : ∀ n i, cap1 p v s0 n i ≤ p.d0 + 5 := fun n i => min_le_right _ _
  have hmain : (∀ s, 0 ≤ s → s < b → (∀ i ∈ range (Dm + 1), k i s = k i (s + 1)) →
      sit p v s0 Dm s = sit p v s0 Dm (s + 1)) ∧
      ∀ i ∈ range (Dm + 1), ch (k i) 0 b ≤ Dm + p.d0 + 5 := by
    constructor
    · intro s _ _ h
      refine Prod.ext ?_ ?_
      · exact h 0 (mem_range.mpr (Nat.succ_pos _))
      · funext i
        show (if i ∈ Icc 1 Dm then cap1 p v s0 s i else 0) =
          if i ∈ Icc 1 Dm then cap1 p v s0 (s + 1) i else 0
        by_cases hi : i ∈ Icc 1 Dm
        · rw [if_pos hi, if_pos hi]
          obtain ⟨h1, h2⟩ := mem_Icc.mp hi
          have h3 := h i (mem_range.mpr (by omega))
          have h0 : i ≠ 0 := by omega
          have h4 : p.d0 + 5 - cap1 p v s0 s i = p.d0 + 5 - cap1 p v s0 (s + 1) i := by
            have e1 : k i s = p.d0 + 5 - cap1 p v s0 s i := if_neg h0
            have e2 : k i (s + 1) = p.d0 + 5 - cap1 p v s0 (s + 1) i := if_neg h0
            rw [← e1, ← e2]
            exact h3
          have h5 := hcap s i
          have h6 := hcap (s + 1) i
          omega
        · rw [if_neg hi, if_neg hi]
    · intro i _
      by_cases h0 : i = 0
      · have e : k i = fun n => p.size (s0 + n) := by
          funext n
          exact if_pos h0
        rw [e]
        refine ch_mono_bound (Nat.zero_le b) (fun n _ _ => p.size_mono (hstep n)) ?_
        have h := hD (s0 + b)
        show p.size (s0 + b) ≤ Dm + p.d0 + 5
        omega
      · have e : k i = fun n => p.d0 + 5 - cap1 p v s0 n i := by
          funext n
          exact if_neg h0
        rw [e]
        refine ch_mono_bound (Nat.zero_le b) (fun n _ _ => ?_) ?_
        · have h1 := div_le_div_of_nonneg_right
            (p.d_anti _ _ (p.tag i) (p.tag v) (hstep n)) (b1_pos (p := p)).le
          have h2 : pen1 p v s0 (n + 1) i ≤ pen1 p v s0 n i := Int.floor_le_floor h1
          have h3 : cap1 p v s0 (n + 1) i ≤ cap1 p v s0 n i :=
            min_le_min_right _ (by omega)
          show p.d0 + 5 - cap1 p v s0 n i ≤ p.d0 + 5 - cap1 p v s0 (n + 1) i
          omega
        · show p.d0 + 5 - cap1 p v s0 b i ≤ Dm + p.d0 + 5
          omega
  have h := ch_family (range (Dm + 1)) k (sit p v s0 Dm) (a := 0) (b := b)
    (B := Dm + p.d0 + 5) hmain.1 hmain.2
  rw [card_range] at h
  exact (ch_image _ b).trans (Nat.add_le_add_right h 1)

/-- Capping does not affect marking: a capped competitor has a negative score, while the
vertex itself has a nonnegative one. -/
theorem marked_of_capped {Dm n : ℕ} (hD : ∀ s, p.size s ≤ Dm) (hv : v ∈ pres p s0 n)
    {x : V → ℕ} (hx : ∀ u, x u ≤ p.d0)
    (h : Marked io (pres p s0 n) (fun i => ((sit p v s0 Dm n).2 i : ℤ)) x) :
    Marked io (pres p s0 n) (pen1 p v s0 n) x := by
  have hval : ∀ i ∈ pres p s0 n, (sit p v s0 Dm n).2 i = cap1 p v s0 n i := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    exact if_pos (mem_Icc.mpr ⟨h1, h2.trans (hD _)⟩)
  have hle : ∀ i, ((cap1 p v s0 n i : ℕ) : ℤ) ≤ pen1 p v s0 n i := by
    intro i
    have h1 : cap1 p v s0 n i ≤ (pen1 p v s0 n i).toNat := min_le_left _ _
    have h2 := Int.toNat_of_nonneg (pen1_nonneg (p := p) (v := v) (s0 := s0) n i)
    omega
  obtain ⟨i, hi, hgap⟩ := h
  -- the winner is not capped
  have hself : (cap1 p v s0 n v : ℤ) = 0 := by
    have h1 := hle v
    rw [pen1_self] at h1
    have h2 : (0 : ℤ) ≤ (cap1 p v s0 n v : ℤ) := Int.natCast_nonneg _
    omega
  have hpos : (0 : ℤ) ≤ (x (io i) : ℤ) - (cap1 p v s0 n i : ℤ) := by
    have hxv : (0 : ℤ) ≤ (x (io v) : ℤ) := Int.natCast_nonneg _
    by_cases e : v = i
    · rw [← e, hself]
      omega
    · have h1 := hgap v hv e
      rw [hval v hv, hval i hi, hself] at h1
      omega
  have hreal : (cap1 p v s0 n i : ℤ) = pen1 p v s0 n i := by
    have h1 := hx (io i)
    have h2 := Int.toNat_of_nonneg (pen1_nonneg (p := p) (v := v) (s0 := s0) n i)
    have h3 : cap1 p v s0 n i = min (pen1 p v s0 n i).toNat (p.d0 + 5) := rfl
    omega
  refine ⟨i, hi, fun j hj hne => ?_⟩
  have h1 := hgap j hj hne
  rw [hval j hj, hval i hi, hreal] at h1
  have h2 := hle j
  omega

/-- If no primary round is marked at time `n`, all rounds fail in the primary situation. -/
theorem prim_none {x y : Fin p.d0 → V → ℕ} (hx : x ∈ Omr V p.d0 p.d0) {n : ℕ}
    (h : prim (withD p io x y) v s0 n = none) (ρ : Fin p.d0) :
    ¬ Marked io (pres p s0 n) (pen1 p v s0 n) (x ρ) := by
  rintro ⟨i, hi, hgap⟩
  have e : ∀ j, score1 (withD p io x y) v s0 ρ n j = (x ρ (io j) : ℤ) - pen1 p v s0 n j := by
    intro j
    show ((arr io p.d0 x ρ j : ℕ) : ℤ) - pen1 p v s0 n j = _
    rw [arr_eq io hx ρ j]
  refine pickFirst_none h ρ (score1 (withD p io x y) v s0 ρ n i) i ⟨ρ.isLt, hi, rfl, ?_⟩
  intro j hj hne
  rw [e, e]
  exact hgap j hj hne

/-- The same for the high rounds in the frozen context reached at time `n`. -/
theorem high_none {x y : Fin p.d0 → V → ℕ} (hy : y ∈ Omr V p.d0 p.d0) {n : ℕ}
    (h : high (withD p io x y) v s0 n = none) (ρ : Fin p.d0) :
    ¬ Marked io (pres p s0 n) (pen2 p io v x (low p io v s0 x n)) (y ρ) := by
  rintro ⟨i, hi, hgap⟩
  have e : ∀ j, score2 (withD p io x y) v (prim (withD p io x y) v s0 n)
      (coh (withD p io x y) v s0 n) (selL (withD p io x y) v s0 n).1 ρ n j =
        (y ρ (io j) : ℤ) - pen2 p io v x (low p io v s0 x n) j := by
    intro j
    show ((arr io p.d0 y ρ j : ℕ) : ℤ) - pen2 p io v x (low p io v s0 x n) j = _
    rw [arr_eq io hy ρ j]
  refine pickFirst_none h ρ (score2 (withD p io x y) v (prim (withD p io x y) v s0 n)
      (coh (withD p io x y) v s0 n) (selL (withD p io x y) v s0 n).1 ρ n i) i
    ⟨ρ.isLt, hi, rfl, ?_⟩
  intro j hj hne
  rw [e, e]
  exact hgap j hj hne

/-- Failure bound for one vertex from its admission on. -/
def epsV (Dm d : ℕ) : ℝ :=
  ((((Dm + 1) * (Dm + d + 5) + 1 : ℕ) : ℝ) + ((d ^ 8 * (Dm + 1) : ℕ) : ℝ)) * (63 / 64 : ℝ) ^ d

/-- The marking of `v` fails at some time up to `b`. -/
def Fails (p : PathData τ) (io : ℕ → V) (v : ℕ) (s0 : ℤ) (b : ℕ)
    (z : (Fin p.d0 → V → ℕ) × (Fin p.d0 → V → ℕ)) : Prop :=
  ∃ n ≤ b, prim (withD p io z.1 z.2) v s0 n = none ∨ high (withD p io z.1 z.2) v s0 n = none

/-- The joint law of the primary and high arrays. -/
def W2 (d : ℕ) (z : (Fin d → V → ℕ) × (Fin d → V → ℕ)) : ℝ := Wr d z.1 * Wr d z.2

variable {Dm : ℕ} (hio : Set.InjOn io ((Icc 1 Dm : Finset ℕ) : Set ℕ)) (hD : ∀ s, p.size s ≤ Dm)
  (hd : 36 ≤ p.d0) (hsize : ∀ s, (p.size s : ℝ) < (3 / 2 : ℝ) ^ (p.d0 - 2))
  (hsmall : (Dm : ℝ) * (1 / 2 : ℝ) ^ (p.d0 - 4) ≤ 1 / 2)

include hio hD hsmall hd in
/-- All rounds fail in one fixed situation with probability at most `(63/64)^d₀`. -/
theorem situation_fail {q : ℕ} (hq : 1 ≤ q) (hqD : q ≤ Dm) (c : ℕ → ℤ) :
    pr (Omr V p.d0 p.d0) (Wr p.d0) (fun X => ∀ ρ, ¬ Marked io (Icc 1 q) c (X ρ)) ≤
      (63 / 64 : ℝ) ^ p.d0 := by
  have h1 : Set.InjOn io ((Icc 1 q : Finset ℕ) : Set ℕ) := by
    refine hio.mono fun i hi => ?_
    obtain ⟨h2, h3⟩ := mem_Icc.mp (mem_coe.mp hi)
    exact mem_coe.mpr (mem_Icc.mpr ⟨h2, h3.trans hqD⟩)
  refine rounds_fail io c h1 ⟨1, mem_Icc.mpr ⟨le_rfl, hq⟩⟩ (by omega) ?_ p.d0
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hsmall
  exact_mod_cast hqD

include hio hD hd hsize hsmall in
/-- **Union bound for one vertex.** -/
theorem vertex_fail (hv : v ∈ pres p s0 0) (b : ℕ) :
    pr (Omr V p.d0 p.d0 ×ˢ Omr V p.d0 p.d0) (W2 p.d0) (Fails p io v s0 b) ≤ epsV Dm p.d0 := by
  set Om := Omr V p.d0 p.d0
  have hW : ∀ x ∈ Om, 0 ≤ Wr p.d0 x := fun x _ => Wr_nonneg _ x
  have hW2 : ∀ z ∈ Om ×ˢ Om, 0 ≤ W2 p.d0 z :=
    fun z _ => mul_nonneg (Wr_nonneg _ _) (Wr_nonneg _ _)
  have hone : ∑ x ∈ Om, Wr p.d0 x = 1 := Wr_sum p.d0 p.d0
  have hvn : ∀ n, v ∈ pres p s0 n := fun n => pres_mono (Nat.zero_le n) hv
  have hq : ∀ n : ℕ, 1 ≤ p.size (s0 + n) := fun n => by
    obtain ⟨h1, h2⟩ := mem_Icc.mp (hvn n)
    exact h1.trans h2
  -- primary failures
  let A : (Fin p.d0 → V → ℕ) → Prop := fun x => ∃ σ ∈ (range (b + 1)).image (sit p v s0 Dm),
    (1 ≤ σ.1 ∧ σ.1 ≤ Dm) ∧ ∀ ρ, ¬ Marked io (Icc 1 σ.1) (fun i => (σ.2 i : ℤ)) (x ρ)
  have hA : pr Om (Wr p.d0) A ≤ (((Dm + 1) * (Dm + p.d0 + 5) + 1 : ℕ) : ℝ) *
      (63 / 64 : ℝ) ^ p.d0 := by
    have h1 := pr_union hW ((range (b + 1)).image (sit p v s0 Dm)) (fun σ x =>
      (1 ≤ σ.1 ∧ σ.1 ≤ Dm) ∧ ∀ ρ, ¬ Marked io (Icc 1 σ.1) (fun i => (σ.2 i : ℤ)) (x ρ))
    refine h1.trans ?_
    have h2 := sum_le_card_nsmul ((range (b + 1)).image (sit p v s0 Dm))
      (fun σ => pr Om (Wr p.d0) fun x => (1 ≤ σ.1 ∧ σ.1 ≤ Dm) ∧
        ∀ ρ, ¬ Marked io (Icc 1 σ.1) (fun i => (σ.2 i : ℤ)) (x ρ)) ((63 / 64 : ℝ) ^ p.d0) ?_
    · refine h2.trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast sit_count hD b
    · intro σ _
      by_cases h3 : 1 ≤ σ.1 ∧ σ.1 ≤ Dm
      · exact (pr_mono hW fun x _ h => h.2).trans
          (situation_fail hio hD hd hsmall h3.1 h3.2 fun i => (σ.2 i : ℤ))
      · have h4 : pr Om (Wr p.d0) (fun x => (1 ≤ σ.1 ∧ σ.1 ≤ Dm) ∧
            ∀ ρ, ¬ Marked io (Icc 1 σ.1) (fun i => (σ.2 i : ℤ)) (x ρ)) = 0 := by
          unfold pr
          refine sum_eq_zero fun x hx => ?_
          exact absurd (mem_filter.mp hx).2.1 h3
        show pr Om (Wr p.d0) (fun x => (1 ≤ σ.1 ∧ σ.1 ≤ Dm) ∧
            ∀ ρ, ¬ Marked io (Icc 1 σ.1) (fun i => (σ.2 i : ℤ)) (x ρ)) ≤ _
        rw [h4]
        positivity
  -- high failures, conditional on the primary arrays
  let B : (Fin p.d0 → V → ℕ) → (Fin p.d0 → V → ℕ) → Prop := fun x y =>
    ∃ σ ∈ (range (b + 1)).image (low p io v s0 x) ×ˢ range (Dm + 1),
      1 ≤ σ.2 ∧ ∀ ρ, ¬ Marked io (Icc 1 σ.2) (pen2 p io v x σ.1) (y ρ)
  have hB : ∀ x ∈ Om, pr Om (Wr p.d0) (B x) ≤ ((p.d0 ^ 8 * (Dm + 1) : ℕ) : ℝ) *
      (63 / 64 : ℝ) ^ p.d0 := by
    intro x _
    have h1 := pr_union hW ((range (b + 1)).image (low p io v s0 x) ×ˢ range (Dm + 1))
      (fun σ y => 1 ≤ σ.2 ∧ ∀ ρ, ¬ Marked io (Icc 1 σ.2) (pen2 p io v x σ.1) (y ρ))
    refine h1.trans ?_
    have h2 := sum_le_card_nsmul ((range (b + 1)).image (low p io v s0 x) ×ˢ range (Dm + 1))
      (fun σ => pr Om (Wr p.d0) fun y => 1 ≤ σ.2 ∧
        ∀ ρ, ¬ Marked io (Icc 1 σ.2) (pen2 p io v x σ.1) (y ρ)) ((63 / 64 : ℝ) ^ p.d0) ?_
    · refine h2.trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h3 : ((range (b + 1)).image (low p io v s0 x)).card ≤ p.d0 ^ 8 := by
        have k1 := ch_image (low p io v s0 x) b
        have k2 : ch (low p io v s0 x) 0 b ≤ ch (data (withD p io x x) v s0) 0 b :=
          ch_comp (fun y => y.1) (data (withD p io x x) v s0) 0 b
        have k3 : ch (data (withD p io x x) v s0) 0 b + 1 ≤ p.d0 ^ 8 :=
          data_changes (p := withD p io x x) hv hsize hd b
        omega
      have h4 : (((range (b + 1)).image (low p io v s0 x)) ×ˢ range (Dm + 1)).card ≤
          p.d0 ^ 8 * (Dm + 1) := by
        rw [card_product, card_range]
        exact Nat.mul_le_mul_right _ h3
      exact_mod_cast h4
    · intro σ hσ
      have h5 : σ.2 ≤ Dm := by
        have h6 := mem_range.mp (mem_product.mp hσ).2
        omega
      by_cases h3 : 1 ≤ σ.2
      · exact (pr_mono hW fun y _ h => h.2).trans
          (situation_fail hio hD hd hsmall h3 h5 (pen2 p io v x σ.1))
      · have h4 : pr Om (Wr p.d0) (fun y => 1 ≤ σ.2 ∧
            ∀ ρ, ¬ Marked io (Icc 1 σ.2) (pen2 p io v x σ.1) (y ρ)) = 0 := by
          unfold pr
          refine sum_eq_zero fun y hy => ?_
          exact absurd (mem_filter.mp hy).2.1 h3
        show pr Om (Wr p.d0) (fun y => 1 ≤ σ.2 ∧
            ∀ ρ, ¬ Marked io (Icc 1 σ.2) (pen2 p io v x σ.1) (y ρ)) ≤ _
        rw [h4]
        positivity
  -- every failure is one of these
  have hcover : pr (Om ×ˢ Om) (W2 p.d0) (Fails p io v s0 b) ≤
      pr (Om ×ˢ Om) (W2 p.d0) (fun z => ∃ i ∈ (univ : Finset Bool),
        (fun (i : Bool) (z : (Fin p.d0 → V → ℕ) × (Fin p.d0 → V → ℕ)) =>
          if i then A z.1 else B z.1 z.2) i z) := by
    refine pr_mono hW2 fun z hz h => ?_
    obtain ⟨hz1, hz2⟩ := mem_product.mp hz
    obtain ⟨n, hn, h1 | h1⟩ := h
    · refine ⟨true, mem_univ _, ?_⟩
      show if (true = true) then A z.1 else B z.1 z.2
      rw [if_pos rfl]
      refine ⟨sit p v s0 Dm n, mem_image_of_mem _ (mem_range.mpr (by omega)),
        ⟨hq n, hD _⟩, fun ρ hm => ?_⟩
      exact prim_none hz1 h1 ρ (marked_of_capped hD (hvn n)
        (fun u => le_of_mem_Om1 (Fintype.mem_piFinset.mp hz1 ρ) u) hm)
    · refine ⟨false, mem_univ _, ?_⟩
      show if (false = true) then A z.1 else B z.1 z.2
      rw [if_neg Bool.false_ne_true]
      refine ⟨(low p io v s0 z.1 n, p.size (s0 + n)), mem_product.mpr
        ⟨mem_image_of_mem _ (mem_range.mpr (by omega)), mem_range.mpr ?_⟩, hq n, fun ρ hm => ?_⟩
      · exact Nat.lt_succ_of_le (hD _)
      · exact high_none hz2 h1 ρ hm
  have hsum := pr_union hW2 (univ : Finset Bool)
    (fun (i : Bool) (z : (Fin p.d0 → V → ℕ) × (Fin p.d0 → V → ℕ)) =>
      if i then A z.1 else B z.1 z.2)
  rw [Fintype.sum_bool] at hsum
  have e1 : pr (Om ×ˢ Om) (W2 p.d0) (fun z => if (true = true) then A z.1 else B z.1 z.2) =
      pr Om (Wr p.d0) A := by
    have h := pr_prod_fst (Om := Om) (W := Wr p.d0) hone A
    rw [← h]
    unfold W2
    congr 1
    funext z
    exact if_pos rfl
  have e2 : pr (Om ×ˢ Om) (W2 p.d0) (fun z => if (false = true) then A z.1 else B z.1 z.2) ≤
      ((p.d0 ^ 8 * (Dm + 1) : ℕ) : ℝ) * (63 / 64 : ℝ) ^ p.d0 := by
    have h := pr_prod_le (Om' := Om) (W' := Wr p.d0) hW hone B hB
    refine le_trans (le_of_eq ?_) h
    unfold W2
    congr 1
    funext z
    exact if_neg Bool.false_ne_true
  have h3 := hcover.trans hsum
  have e1' := e1.le.trans hA
  unfold epsV
  rw [add_mul]
  exact h3.trans (add_le_add e1' e2)

/-! ### All vertices of a path -/

theorem time_shift (m k : ℕ) : s0 + ((m + k : ℕ) : ℤ) = s0 + (m : ℤ) + (k : ℤ) := by
  push_cast
  ring

/-- The construction only depends on absolute depth. -/
theorem prim_shift (q : PathData τ) (m k : ℕ) :
    prim q v s0 (m + k) = prim q v (s0 + m) k := by
  unfold prim table Win pres score1
  simp only [time_shift]

theorem coh_shift (q : PathData τ) (m k : ℕ) :
    coh q v s0 (m + k) = coh q v (s0 + m) k := by
  unfold coh
  rw [prim_shift, time_shift]

theorem selL_shift (q : PathData τ) (m k : ℕ) :
    selL q v s0 (m + k) = selL q v (s0 + m) k := by
  unfold selL
  rw [prim_shift, coh_shift]
  congr 1
  funext l
  unfold ballLog
  rw [time_shift]

theorem high_shift (q : PathData τ) (m k : ℕ) :
    high q v s0 (m + k) = high q v (s0 + m) k := by
  unfold high
  rw [prim_shift, coh_shift, selL_shift]
  have hP : pres q s0 (m + k) = pres q (s0 + m) k := by
    unfold pres
    rw [time_shift]
  congr 1
  funext ρ g w
  show (ρ < q.d0 ∧ w ∈ pres q s0 (m + k) ∧ _ ∧ ∀ x ∈ pres q s0 (m + k), _) = _
  rw [hP]
  rfl

/-- Some needed marking fails somewhere on the path of length `b` below depth `s₀`. -/
def PathFails (p : PathData τ) (io : ℕ → V) (s0 : ℤ) (b : ℕ)
    (z : (Fin p.d0 → V → ℕ) × (Fin p.d0 → V → ℕ)) : Prop :=
  ∃ n ≤ b, ∃ v ∈ pres p s0 n,
    prim (withD p io z.1 z.2) v s0 n = none ∨ high (withD p io z.1 z.2) v s0 n = none

include hio hD hd hsize hsmall in
/-- **The pathwise failure bound of Lemma 6.3**, uniform in the length of the path. -/
theorem path_fail (s0 : ℤ) (b : ℕ) :
    pr (Omr V p.d0 p.d0 ×ˢ Omr V p.d0 p.d0) (W2 p.d0) (PathFails p io s0 b) ≤
      (Dm : ℝ) * epsV Dm p.d0 := by
  set Om := Omr V p.d0 p.d0
  have hW2 : ∀ z ∈ Om ×ˢ Om, 0 ≤ W2 p.d0 z :=
    fun z _ => mul_nonneg (Wr_nonneg _ _) (Wr_nonneg _ _)
  have heps : 0 ≤ epsV Dm p.d0 := by
    unfold epsV
    positivity
  -- failures of `v`, counted from its admission
  let F : ℕ → (Fin p.d0 → V → ℕ) × (Fin p.d0 → V → ℕ) → Prop := fun v z =>
    ∃ m, v ∈ pres p (s0 + (m : ℤ)) 0 ∧ (∀ m' < m, v ∉ pres p s0 m') ∧
      Fails p io v (s0 + m) b z
  have hpres : ∀ m : ℕ, pres p (s0 + (m : ℤ)) 0 = pres p s0 m := by
    intro m
    unfold pres
    rw [Nat.cast_zero, add_zero]
  have h1 : pr (Om ×ˢ Om) (W2 p.d0) (PathFails p io s0 b) ≤
      pr (Om ×ˢ Om) (W2 p.d0) (fun z => ∃ v ∈ Icc 1 Dm, F v z) := by
    refine pr_mono hW2 fun z _ h => ?_
    obtain ⟨n, hn, v, hv, hf⟩ := h
    obtain ⟨hv1, hv2⟩ := mem_Icc.mp hv
    refine ⟨v, mem_Icc.mpr ⟨hv1, hv2.trans (hD _)⟩, ?_⟩
    have hex : ∃ m, v ∈ pres p s0 m := ⟨n, hv⟩
    have hmn : Nat.find hex ≤ n := Nat.find_min' hex hv
    refine ⟨Nat.find hex, ?_, fun m' hm' => Nat.find_min hex hm', n - Nat.find hex, by omega, ?_⟩
    · rw [hpres]
      exact Nat.find_spec hex
    · have e : n = Nat.find hex + (n - Nat.find hex) := by omega
      rw [e, prim_shift, high_shift] at hf
      exact hf
  refine h1.trans ((pr_union hW2 (Icc 1 Dm) F).trans ?_)
  have h2 := sum_le_card_nsmul (Icc 1 Dm) (fun v => pr (Om ×ˢ Om) (W2 p.d0) (F v))
    (epsV Dm p.d0) ?_
  · rwa [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h2
  · intro v _
    by_cases hex : ∃ m, v ∈ pres p s0 m
    · -- the admission time is unique
      have h3 : pr (Om ×ˢ Om) (W2 p.d0) (F v) ≤
          pr (Om ×ˢ Om) (W2 p.d0) (Fails p io v (s0 + (Nat.find hex : ℕ)) b) := by
        refine pr_mono hW2 fun z _ h => ?_
        obtain ⟨m, k1, k2, k3⟩ := h
        rw [hpres] at k1
        have e : Nat.find hex = m := by
          refine le_antisymm (Nat.find_min' hex k1) ?_
          by_contra hlt
          exact k2 _ (not_le.mp hlt) (Nat.find_spec hex)
        rw [e]
        exact k3
      refine h3.trans (vertex_fail hio hD hd hsize hsmall ?_ b)
      rw [hpres]
      exact Nat.find_spec hex
    · have h3 : pr (Om ×ˢ Om) (W2 p.d0) (F v) = 0 := by
        unfold pr
        refine sum_eq_zero fun z hz => ?_
        obtain ⟨m, k1, _⟩ := (mem_filter.mp hz).2
        rw [hpres] at k1
        exact absurd ⟨m, k1⟩ hex
      show pr (Om ×ˢ Om) (W2 p.d0) (F v) ≤ _
      rw [h3]
      exact heps

end Path

/-! ### Smallness -/

section Smallness

open Filter Topology

/-- `Dm · epsV` is dominated by an exponentially small quantity in `d₀`. -/
theorem epsD_le {Dm d : ℕ} (hd : 1 ≤ d) (hlog : (Dm : ℝ) ≤ Real.exp (d / 1000)) :
    (Dm : ℝ) * epsV Dm d ≤ 17 * 100 ^ 8 * (((d : ℝ) / 100) ^ 8 * Real.exp (-((d : ℝ) / 100))) := by
  set E := Real.exp ((d : ℝ) / 1000) with hE
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) ≤ Dm := Nat.cast_nonneg _
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hd8 : (d : ℝ) ≤ (d : ℝ) ^ 8 := le_self_pow₀ hd1 (by norm_num)
  have hd8' : (1 : ℝ) ≤ (d : ℝ) ^ 8 := one_le_pow₀ hd1
  -- the polynomial factor
  have h1 : ((((Dm + 1) * (Dm + d + 5) + 1 : ℕ) : ℝ) + ((d ^ 8 * (Dm + 1) : ℕ) : ℝ)) ≤
      E ^ 2 * (17 * (d : ℝ) ^ 8) := by
    push_cast
    have a1 : (Dm : ℝ) + 1 ≤ 2 * E := by linarith
    have a2 : (Dm : ℝ) + d + 5 ≤ E * (d + 6) := by
      have k := mul_nonneg (sub_nonneg.mpr hE1) (by linarith : (0 : ℝ) ≤ (d : ℝ) + 5)
      nlinarith
    have a3 : ((Dm : ℝ) + 1) * (Dm + d + 5) ≤ (2 * E) * (E * (d + 6)) :=
      mul_le_mul a1 a2 (by positivity) (by positivity)
    have a4 : (d : ℝ) ^ 8 * (Dm + 1) ≤ (d : ℝ) ^ 8 * (2 * E) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have a5 : E ≤ E ^ 2 := le_self_pow₀ hE1 (by norm_num)
    have a6 : (1 : ℝ) ≤ E ^ 2 := one_le_pow₀ hE1
    have a7 : (d : ℝ) ^ 8 * (2 * E) ≤ (d : ℝ) ^ 8 * (2 * E ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a8 : E ^ 2 * (2 * (d + 6) + 1) ≤ E ^ 2 * (15 * (d : ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a9 : (2 * E) * (E * (d + 6)) + 1 ≤ E ^ 2 * (2 * (d + 6) + 1) := by
      have e : (2 * E) * (E * (d + 6)) = E ^ 2 * (2 * (d + 6)) := by ring
      rw [e, mul_add]
      linarith
    have a10 : E ^ 2 * (17 * (d : ℝ) ^ 8) =
        E ^ 2 * (15 * (d : ℝ) ^ 8) + (d : ℝ) ^ 8 * (2 * E ^ 2) := by ring
    rw [a10]
    linarith
  -- the failure factor
  have h2 : (63 / 64 : ℝ) ^ d ≤ Real.exp (-((d : ℝ) / 64)) := by
    have k1 : (63 / 64 : ℝ) ≤ Real.exp (-(1 / 64)) := by
      have k2 := Real.add_one_le_exp (-(1 / 64 : ℝ))
      linarith
    calc (63 / 64 : ℝ) ^ d ≤ Real.exp (-(1 / 64)) ^ d := pow_le_pow_left₀ (by norm_num) k1 d
      _ = Real.exp ((d : ℝ) * (-(1 / 64))) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp (-((d : ℝ) / 64)) := by
          congr 1
          ring
  have h3 : E ^ 3 * Real.exp (-((d : ℝ) / 64)) ≤ Real.exp (-((d : ℝ) / 100)) := by
    have k1 : E ^ 3 = Real.exp ((3 : ℕ) * ((d : ℝ) / 1000)) := (Real.exp_nat_mul _ 3).symm
    rw [k1, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    linarith
  have hE3 : (0 : ℝ) ≤ E ^ 2 * (17 * (d : ℝ) ^ 8) := by positivity
  calc (Dm : ℝ) * epsV Dm d
      ≤ E * ((E ^ 2 * (17 * (d : ℝ) ^ 8)) * Real.exp (-((d : ℝ) / 64))) := by
        unfold epsV
        refine mul_le_mul hlog (mul_le_mul h1 h2 (by positivity) hE3) (by positivity)
          (by positivity)
    _ = 17 * (d : ℝ) ^ 8 * (E ^ 3 * Real.exp (-((d : ℝ) / 64))) := by ring
    _ ≤ 17 * (d : ℝ) ^ 8 * Real.exp (-((d : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 17 * 100 ^ 8 * (((d : ℝ) / 100) ^ 8 * Real.exp (-((d : ℝ) / 100))) := by ring

/-- **The union bound tends to zero.**  For every `ε` there is a threshold for `d₀` past
which every `Dm` with `1000 log Dm ≤ d₀` has failure probability at most `ε`. -/
theorem epsD_small {e : ℝ} (he : 0 < e) : ∃ d1 : ℕ, ∀ d Dm : ℕ, d1 ≤ d →
    (Dm : ℝ) ≤ Real.exp (d / 1000) → (Dm : ℝ) * epsV Dm d ≤ e := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
  have h2 : Tendsto (fun d : ℕ => (d : ℝ) / 100) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have h3 := (h1.comp h2).const_mul (17 * 100 ^ 8 : ℝ)
  rw [mul_zero] at h3
  obtain ⟨d1, hd1⟩ := eventually_atTop.mp (h3.eventually_lt_const he)
  refine ⟨max d1 1, fun d Dm hd hlog => ?_⟩
  have h4 := hd1 d ((le_max_left _ _).trans hd)
  have h5 := epsD_le ((le_max_right _ _).trans hd) hlog
  exact h5.trans h4.le

/-- With `d₀ = ⌈1000 log (2 Dm)⌉` the hypotheses of `path_fail` on the sizes hold. -/
theorem size_hyp {Dm d : ℕ} (hD : 1 ≤ Dm) (hd : 1000 * Real.log (2 * Dm) ≤ d) :
    (Dm : ℝ) ≤ Real.exp (d / 1000) ∧ (Dm : ℝ) < (3 / 2 : ℝ) ^ (d - 2) ∧
      (Dm : ℝ) * (1 / 2 : ℝ) ^ (d - 4) ≤ 1 / 2 := by
  have hD1 : (1 : ℝ) ≤ Dm := by exact_mod_cast hD
  have h0 : 2 * (Dm : ℝ) ≤ Real.exp (d / 1000) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]
    linarith
  -- `d ≥ 1000 log 2 > 600`
  have hbig : 600 ≤ d := by
    have k1 : Real.log 2 ≤ Real.log (2 * Dm) := Real.log_le_log (by norm_num) (by linarith)
    have k2 := Real.log_two_gt_d9
    have k3 : (600 : ℝ) ≤ d := by linarith
    exact_mod_cast k3
  have hbase : Real.exp ((d : ℝ) / 1000) ≤ (3 / 2 : ℝ) ^ (d - 4) := by
    have k1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    obtain ⟨m, hm⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
    have hm3 : 596 ≤ m := by omega
    have hm3' : (596 : ℝ) ≤ m := by exact_mod_cast hm3
    have k2 : Real.exp (1 / 3) ≤ 3 / 2 := by
      have k3 : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
      by_contra hlt
      have k4 : (3 / 2 : ℝ) ^ 3 < Real.exp (1 / 3) ^ 3 :=
        pow_lt_pow_left₀ (not_le.mp hlt) (by norm_num) (by norm_num)
      rw [k3] at k4
      norm_num at k4
      linarith
    have k5 : d - 4 = m := by omega
    rw [k5]
    calc Real.exp ((d : ℝ) / 1000) ≤ Real.exp ((m : ℝ) * (1 / 3)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hm]
          push_cast
          linarith
      _ = Real.exp (1 / 3) ^ m := Real.exp_nat_mul _ m
      _ ≤ (3 / 2 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le k2 m
  have h1 : (3 / 2 : ℝ) ^ (d - 4) ≤ (3 / 2 : ℝ) ^ (d - 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (3 / 2 : ℝ) ^ (d - 4) ≤ (2 : ℝ) ^ (d - 4) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine ⟨by linarith, by linarith, ?_⟩
  have h3 : (0 : ℝ) < (1 / 2) ^ (d - 4) := by positivity
  have h4 : (2 : ℝ) ^ (d - 4) * (1 / 2 : ℝ) ^ (d - 4) = 1 := by
    rw [← mul_pow]
    norm_num
  have h5 : (Dm : ℝ) ≤ (2 : ℝ) ^ (d - 4) / 2 := by linarith
  calc (Dm : ℝ) * (1 / 2 : ℝ) ^ (d - 4) ≤ (2 : ℝ) ^ (d - 4) / 2 * (1 / 2 : ℝ) ^ (d - 4) :=
        mul_le_mul_of_nonneg_right h5 h3.le
    _ = (2 : ℝ) ^ (d - 4) * (1 / 2 : ℝ) ^ (d - 4) / 2 := by ring
    _ = 1 / 2 := by rw [h4]

end Smallness

/-! ### Averaging over the root -/

section Averaging

open MeasureTheory

variable {X α ι : Type*} [MeasurableSpace X]

/-- **Fixed delay arrays with a small failure set.**  If at almost every spatial point the
arrays fail with probability at most `e`, some realization fails on a set of measure at most
`e` times the total. -/
theorem exists_good_arrays (nu : Measure X) [IsFiniteMeasure nu] (Om : Finset α) (W : α → ℝ)
    (hW : ∀ w ∈ Om, 0 ≤ W w) (h1 : ∑ w ∈ Om, W w = 1) (F : α → Set X)
    (hF : ∀ w ∈ Om, MeasurableSet (F w)) {e : ℝ}
    (h : ∀ᵐ t ∂nu, pr Om W (fun w => t ∈ F w) ≤ e) :
    ∃ w ∈ Om, nu.real (F w) ≤ e * nu.real Set.univ := by
  have hne : Om.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [h0, sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨w0, hw0, hmin⟩ := exists_min_image Om (fun w => nu.real (F w)) hne
  refine ⟨w0, hw0, ?_⟩
  have hint : ∀ w ∈ Om, Integrable (fun t => W w * (F w).indicator (1 : X → ℝ) t) nu :=
    fun w hw => ((integrable_const (1 : ℝ)).indicator (hF w hw)).const_mul (W w)
  have e1 : ∑ w ∈ Om, W w * nu.real (F w) =
      ∫ t, ∑ w ∈ Om, W w * (F w).indicator (1 : X → ℝ) t ∂nu := by
    rw [integral_finsetSum Om hint]
    refine sum_congr rfl fun w hw => ?_
    rw [integral_const_mul, integral_indicator_one (hF w hw)]
  have e2 : ∫ t, ∑ w ∈ Om, W w * (F w).indicator (1 : X → ℝ) t ∂nu ≤ ∫ _t, e ∂nu := by
    refine integral_mono_ae (integrable_finsetSum Om hint) (integrable_const e) ?_
    filter_upwards [h] with t ht
    refine le_trans (le_of_eq ?_) ht
    unfold pr
    rw [sum_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases hm : t ∈ F w
    · rw [if_pos hm, Set.indicator_of_mem hm, Pi.one_apply, mul_one]
    · rw [if_neg hm, Set.indicator_of_notMem hm, mul_zero]
  rw [integral_const, smul_eq_mul] at e2
  calc nu.real (F w0) = ∑ w ∈ Om, W w * nu.real (F w0) := by rw [← sum_mul, h1, one_mul]
    _ ≤ ∑ w ∈ Om, W w * nu.real (F w) :=
        sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hmin w hw) (hW w hw)
    _ ≤ nu.real Set.univ * e := by
        rw [e1]
        exact e2
    _ = e * nu.real Set.univ := mul_comm _ _

/-- **Exceptional roots.**  The first cells where a marking fails are disjoint and contained
in the failure set, so their total length is at most its measure. -/
theorem first_failure_length (nu : Measure X) [IsFiniteMeasure nu] (I : Finset ι)
    (cell : ι → Set X) (F : Set X) (hd : Set.PairwiseDisjoint (I : Set ι) cell)
    (hm : ∀ i ∈ I, MeasurableSet (cell i)) (hF : ∀ i ∈ I, cell i ⊆ F) :
    ∑ i ∈ I, nu.real (cell i) ≤ nu.real F := by
  rw [← measureReal_biUnion_finset hd hm]
  exact measureReal_mono (Set.iUnion₂_subset hF)

end Averaging

/-! ### Lemma 6.3 assembled -/

section Final

open MeasureTheory

variable {X τ V : Type*} [MeasurableSpace X] [Fintype V]

/-- **Lemma 6.3, exceptional roots.**  Attach to every spatial point `t` of the root its
path: tags, distances and list sizes `P t`, and an injective identification `io t` of its
admission indices with the vertices of the whole tree.  For every `ε` and all sufficiently
large `d₀ ≥ 1000 log (2 Dm)`, one realization of the delay arrays makes the failure set
have measure at most `ε |R|`; no bound on the number of vertices or on the depth enters. -/
theorem exceptional_roots {e : ℝ} (he : 0 < e) : ∃ d1 : ℕ, ∀ (d Dm : ℕ), d1 ≤ d → 1 ≤ Dm →
    1000 * Real.log (2 * Dm) ≤ d →
    ∀ (nu : Measure X) [IsFiniteMeasure nu] (P : X → PathData τ) (hP : ∀ t, (P t).d0 = d)
      (io : X → ℕ → V) (s0 : ℤ) (b : ℕ),
      (∀ t, Set.InjOn (io t) ((Icc 1 Dm : Finset ℕ) : Set ℕ)) → (∀ t s, (P t).size s ≤ Dm) →
      (∀ x y : Fin d → V → ℕ, MeasurableSet {t | PathFails (P t) (io t) s0 b
        (fun ρ => x (Fin.cast (hP t) ρ), fun ρ => y (Fin.cast (hP t) ρ))}) →
      ∃ x ∈ Omr V d d, ∃ y ∈ Omr V d d,
        nu.real {t | PathFails (P t) (io t) s0 b
          (fun ρ => x (Fin.cast (hP t) ρ), fun ρ => y (Fin.cast (hP t) ρ))} ≤
            e * nu.real Set.univ := by
  obtain ⟨d1, hd1⟩ := epsD_small he
  refine ⟨max d1 36, fun d Dm hd hDm hlog nu _ P hP io s0 b hio hD hmeas => ?_⟩
  obtain ⟨k1, k2, k3⟩ := size_hyp hDm hlog
  have hd36 : 36 ≤ d := (le_max_right _ _).trans hd
  have hsmall := hd1 d Dm ((le_max_left _ _).trans hd) k1
  -- one path; the equality `(P t).d0 = d` is eliminated by substitution
  have key : ∀ (q : PathData τ) (hq : q.d0 = d) (j : ℕ → V), Set.InjOn j ((Icc 1 Dm : Finset ℕ) : Set ℕ) →
      (∀ s, q.size s ≤ Dm) →
      pr (Omr V d d ×ˢ Omr V d d) (W2 d) (fun z => PathFails q j s0 b
        (fun ρ => z.1 (Fin.cast hq ρ), fun ρ => z.2 (Fin.cast hq ρ))) ≤ e := by
    intro q hq j hj hsz
    subst hq
    refine le_trans ?_ hsmall
    refine path_fail (p := q) (io := j) hj hsz hd36 (fun s => ?_) k3 s0 b
    refine lt_of_le_of_lt ?_ k2
    exact_mod_cast hsz s
  have hsum : ∑ z ∈ Omr V d d ×ˢ Omr V d d, W2 d z = 1 := by
    rw [sum_product]
    show ∑ x ∈ Omr V d d, ∑ y ∈ Omr V d d, Wr d x * Wr d y = 1
    rw [← sum_mul_sum, Wr_sum, one_mul]
  obtain ⟨z, hz, hle⟩ := exists_good_arrays nu (Omr V d d ×ˢ Omr V d d) (W2 d)
    (fun z _ => mul_nonneg (Wr_nonneg _ _) (Wr_nonneg _ _)) hsum
    (fun z => {t | PathFails (P t) (io t) s0 b
      (fun ρ => z.1 (Fin.cast (hP t) ρ), fun ρ => z.2 (Fin.cast (hP t) ρ))})
    (fun z _ => hmeas z.1 z.2)
    (Filter.Eventually.of_forall fun t => key (P t) (hP t) (io t) (hio t) (hD t))
  obtain ⟨hz1, hz2⟩ := mem_product.mp hz
  exact ⟨z.1, hz1, z.2, hz2, hle⟩

end Final

end

end OpenAI086.Manuscript.Mask

#print axioms OpenAI086.Manuscript.Mask.marked_prob
#print axioms OpenAI086.Manuscript.Mask.path_fail
#print axioms OpenAI086.Manuscript.Mask.exceptional_roots
