import Mathlib

/-!
# Lemma 6.4 of the manuscript (pp. 42-45): mask inclusion, closure, separation

The file formalizes the frozen-profile construction of Section 6.2 and the
historical ball masks of Section 6.3 along one spatial path, and proves all
three assertions of Lemma 6.4.  It depends on Mathlib only.

Modelling conventions.

* The vertices present on a path are identified with their admission indices
  `1, 2, ...`; at depth `s` the present list is `1, ..., size s`.
* `d s a b` is the graph distance `d_s` *truncated at a finite height*
  `≥ (d₀+6) b₁`.  Truncation keeps the pseudometric axioms and monotonicity in
  `s`, removes the value `∞`, and changes neither the clipped profiles, nor the
  marked winners, nor any inequality `d_s ≤ h` with `h ≤ H_max + 1`.
* The profile `f_a` has the additional competitor value `(g-5) b₁`, which is
  below every clipping level `T_l`; so the clipped profiles are those of the paper,
  including the case of an empty maximum.
* "First" marked round and the change counter play no role in the proof.  A
  group records the round that was used; two groups have the same colour when
  their metadata agree.
* Overlapping cells `I ⊇ J` and a certificate below `J` lie on one path, so the
  separation assertion is a statement about a single path.
-/

namespace OpenAI086.Manuscript.Mask

open Finset
open scoped Classical

noncomputable section

/-! ### Clipping -/

def clip (T U x : ℝ) : ℝ := min U (max T x)

theorem le_clip {T U : ℝ} (h : T ≤ U) (x : ℝ) : T ≤ clip T U x :=
  le_min h (le_max_left _ _)

theorem clip_le (T U x : ℝ) : clip T U x ≤ U := min_le_left _ _

theorem clip_eq_low {T U x : ℝ} (h : T ≤ U) (hx : x ≤ T) : clip T U x = T := by
  unfold clip
  rw [max_eq_left hx, min_eq_right h]

theorem clip_le_add {T U x y r : ℝ} (hr : 0 ≤ r) (h : x ≤ y + r) :
    clip T U x ≤ clip T U y + r := by
  have h1 : clip T U x - r ≤ clip T U y := by
    unfold clip
    refine le_min ?_ ?_
    · linarith [min_le_left U (max T x)]
    · have h2 : max T x ≤ max T y + r :=
        max_le (by linarith [le_max_left T y]) (by linarith [le_max_right T y])
      linarith [min_le_right U (max T x)]
  linarith

theorem clip_lip {T U x y r : ℝ} (hr : 0 ≤ r) (h1 : x ≤ y + r) (h2 : y ≤ x + r) :
    |clip T U x - clip T U y| ≤ r := by
  have a := clip_le_add (T := T) (U := U) hr h1
  have b := clip_le_add (T := T) (U := U) hr h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem clip_raise {T T' U : ℝ} (h1 : T ≤ T') (h2 : T' ≤ U) (x : ℝ) :
    clip T' U x = max T' (clip T U x) := by
  unfold clip
  rw [max_min_distrib_left, max_eq_right h2, ← max_assoc, max_eq_left h1]

/-- Raising the lower level contracts clipped differences. -/
theorem clip_raise_dist {T T' U : ℝ} (h1 : T ≤ T') (h2 : T' ≤ U) (x y : ℝ) :
    |clip T' U x - clip T' U y| ≤ |clip T U x - clip T U y| := by
  rw [clip_raise h1 h2, clip_raise h1 h2]
  set u := clip T U x
  set v := clip T U y
  have hu : u - v ≤ |u - v| := le_abs_self _
  have hv : v - u ≤ |u - v| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have hn : 0 ≤ |u - v| := abs_nonneg _
  have k1 : max T' u ≤ max T' v + |u - v| :=
    max_le (by linarith [le_max_left T' v]) (by linarith [le_max_right T' v])
  have k2 : max T' v ≤ max T' u + |u - v| :=
    max_le (by linarith [le_max_left T' u]) (by linarith [le_max_right T' u])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem le_of_clip_le {T U x y : ℝ} (h : clip T U x ≤ y) (hy : y < U) : x ≤ y := by
  by_contra hx
  have hx' : y < x := not_le.mp hx
  have h1 : y < clip T U x := lt_min hy (lt_of_lt_of_le hx' (le_max_right _ _))
  linarith

/-! ### Data on one path -/

/-- The data of Section 6.2 along a path. -/
structure PathData (τ : Type*) where
  /-- curvature tag of a vertex -/
  tag : ℕ → τ
  /-- (truncated) graph distance at each absolute depth -/
  d : ℤ → τ → τ → ℝ
  d_nonneg : ∀ s a b, 0 ≤ d s a b
  d_self : ∀ s a, d s a a = 0
  d_symm : ∀ s a b, d s a b = d s b a
  d_tri : ∀ s a b c, d s a c ≤ d s a b + d s b c
  /-- refining a cell only adds edges -/
  d_anti : ∀ s t a b, s ≤ t → d t a b ≤ d s a b
  /-- number of vertices admitted by depth `s` -/
  size : ℤ → ℕ
  size_mono : Monotone size
  d0 : ℕ
  d0_large : 10 ≤ d0
  Hmax : ℕ
  /-- primary delays: round, vertex -/
  D : ℕ → ℕ → ℕ
  D_le : ∀ r v, D r v ≤ d0
  /-- high delays: round, vertex -/
  E : ℕ → ℕ → ℕ
  E_le : ∀ r v, E r v ≤ d0

/-- The colour metadata: primary round and score, equality case (`none`) or
separating length level, `l`, `n`, high round and high score. -/
structure Color where
  round : ℕ
  g : ℤ
  level : Option ℕ
  l : ℕ
  n : ℕ
  hround : ℕ
  g2 : ℤ

/-- A group: the colour, both winning identities, and the cohort block. -/
@[ext]
structure GroupData where
  col : Color
  z : ℕ
  a : ℕ
  block : ℕ

variable {τ : Type*} (p : PathData τ) (G : GroupData)

namespace PathData

/-- `b₂ = 100 (H_max + 1)`. -/
def b2 : ℝ := 100 * ((p.Hmax : ℝ) + 1)

/-- `b₁ = d₀^10 b₂ (H_max + 1)`. -/
def b1 : ℝ := (p.d0 : ℝ) ^ 10 * p.b2 * ((p.Hmax : ℝ) + 1)

/-- `R_l = 10 l (d₀ + 1) b₂`. -/
def R (l : ℕ) : ℝ := 10 * (l : ℝ) * ((p.d0 : ℝ) + 1) * p.b2

/-- The increment `b₁ / (2 d₀)` of the levels `T_l`. -/
def step : ℝ := p.b1 / (2 * (p.d0 : ℝ))

end PathData

/-- The frozen prefix `W`. -/
def GroupData.W : Finset ℕ :=
  match G.col.level with
  | none => Icc 1 G.z
  | some e => Icc 1 ((2 * G.block + 1) * 2 ^ e - 1)

/-- `T_l = (g-3) b₁ + l b₁ / (2 d₀)`. -/
def T (l : ℕ) : ℝ := ((G.col.g : ℝ) - 3) * p.b1 + (l : ℝ) * p.step

/-- `U = (g-2) b₁`. -/
def U : ℝ := ((G.col.g : ℝ) - 2) * p.b1

/-- The rival values together with the harmless base value. -/
def profSet (x : τ) (s : ℤ) : Finset ℝ :=
  insert (((G.col.g : ℝ) - 5) * p.b1)
    ((G.W.erase G.z).image fun w => p.b1 * (p.D G.col.round w : ℝ) - p.d s (p.tag w) x)

/-- The profile `f_x(s)`. -/
def prof (x : τ) (s : ℤ) : ℝ := (profSet p G x s).max' (insert_nonempty _ _)

/-- The clipped profile `C_l(f_x(s))`. -/
def cprof (l : ℕ) (x : τ) (s : ℤ) : ℝ := clip (T p G l) (U p G) (prof p G x s)

/-- The frozen pseudometric `d^{(l)}`: the supremum over all absolute depths. -/
def dm (l : ℕ) (x y : τ) : ℝ := ⨆ s : ℤ, |cprof p G l x s - cprof p G l y s|

/-- The currently present part of a closed ball of `d^{(l)}`. -/
def ball (l : ℕ) (r : ℝ) (v : ℕ) (s : ℤ) : Finset ℕ :=
  (Icc 1 (p.size s)).filter fun w => dm p G l (p.tag v) (p.tag w) ≤ r

/-- `v` is a central vertex assigned to the group `G` at depth `s`, that is, an
*actual use* of `G` with center `v`. -/
structure Central (s : ℤ) (v : ℕ) : Prop where
  v_mem : v ∈ Icc 1 (p.size s)
  z_mem : G.z ∈ Icc 1 (p.size s)
  a_mem : G.a ∈ Icc 1 (p.size s)
  /-- the primary winner has top score `g` ... -/
  z_score : (p.D G.col.round G.z : ℤ) - ⌊p.d s (p.tag G.z) (p.tag v) / p.b1⌋ = G.col.g
  /-- ... and beats every other present vertex by at least five -/
  z_gap : ∀ w ∈ Icc 1 (p.size s), w ≠ G.z →
    (p.D G.col.round w : ℤ) - ⌊p.d s (p.tag w) (p.tag v) / p.b1⌋ ≤ G.col.g - 5
  /-- the cohort: equality, or `z` and the list size in the two halves of a block -/
  cohort : match G.col.level with
    | none => p.size s = G.z ∧ G.block = 0
    | some e => G.z / 2 ^ e = 2 * G.block ∧ p.size s / 2 ^ e = 2 * G.block + 1
  l_pos : 1 ≤ G.col.l
  l_lt : G.col.l < p.d0
  /-- both ball cardinalities have floor logarithm `n` to base `3/2` -/
  low_ge : (3 / 2 : ℝ) ^ G.col.n ≤ ((ball p G G.col.l (p.R G.col.l) v s).card : ℝ)
  high_lt : ((ball p G (G.col.l + 1) (p.R (G.col.l + 1)) v s).card : ℝ) <
    (3 / 2 : ℝ) ^ (G.col.n + 1)
  /-- the high winner has score `g₂` and beats its rivals by at least five -/
  a_score : (p.E G.col.hround G.a : ℤ) -
    ⌊dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) / p.b2⌋ = G.col.g2
  a_gap : ∀ w ∈ Icc 1 (p.size s), w ≠ G.a → (p.E G.col.hround w : ℤ) -
    ⌊dm p G (G.col.l + 1) (p.tag w) (p.tag v) / p.b2⌋ ≤ G.col.g2 - 5

/-- The pad-`h` mask of `G` at depth `s`, formula (12), with a historical witness. -/
def InMask (h : ℝ) (s : ℤ) (b : ℕ) : Prop :=
  b ∈ Icc 1 (p.size s) ∧ ∃ s0 ≤ s, ∃ v0, Central p G s0 v0 ∧
    ((G.col.g : ℝ) - 1) * p.b1 - h ≤
      p.b1 * (p.D G.col.round G.z : ℝ) - p.d s (p.tag G.z) (p.tag b) ∧
    dm p G (G.col.l + 1) (p.tag b) (p.tag v0) ≤ h ∧
    dm p G G.col.l (p.tag b) (p.tag v0) ≤ 10 * p.R G.col.l * h

/-! ### Constants -/

variable {p G}

theorem d0_pos : (10 : ℝ) ≤ p.d0 := by exact_mod_cast p.d0_large

theorem b2_ge : 100 * ((p.Hmax : ℝ) + 1) ≤ p.b2 := le_rfl

theorem b2_pos : 0 < p.b2 := by
  unfold PathData.b2
  positivity

theorem b1_ge : 1000 * ((p.Hmax : ℝ) + 1) ≤ p.b1 := by
  have h0 := d0_pos (p := p)
  have hH : (0 : ℝ) ≤ p.Hmax := Nat.cast_nonneg _
  have h1 : (10 : ℝ) ≤ (p.d0 : ℝ) ^ 10 :=
    h0.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h2 : (100 : ℝ) ≤ p.b2 := by
    unfold PathData.b2
    linarith
  have h3 : (1000 : ℝ) ≤ (p.d0 : ℝ) ^ 10 * p.b2 := by
    have := mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith
  unfold PathData.b1
  exact mul_le_mul_of_nonneg_right h3 (by linarith)

theorem b1_pos : 0 < p.b1 := by
  have hH : (0 : ℝ) ≤ p.Hmax := Nat.cast_nonneg _
  linarith [b1_ge (p := p)]

theorem step_pos : 0 < p.step := by
  have h0 := d0_pos (p := p)
  unfold PathData.step
  exact div_pos b1_pos (by linarith)

theorem two_d0_step : 2 * (p.d0 : ℝ) * p.step = p.b1 := by
  have h0 := d0_pos (p := p)
  unfold PathData.step
  have h : 2 * (p.d0 : ℝ) ≠ 0 := (mul_pos two_pos (by linarith : (0 : ℝ) < p.d0)).ne'
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ h]

theorem R_ge_one {l : ℕ} (hl : 1 ≤ l) : 1 ≤ p.R l := by
  have h0 := d0_pos (p := p)
  have hH : (0 : ℝ) ≤ p.Hmax := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h2 : (1 : ℝ) ≤ p.b2 := by
    unfold PathData.b2
    linarith
  have h3 : (1 : ℝ) ≤ 10 * (l : ℝ) := by linarith
  have h4 : (1 : ℝ) ≤ 10 * (l : ℝ) * ((p.d0 : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le h3 (by linarith)
  exact one_le_mul_of_one_le_of_one_le h4 h2

theorem R_succ (l : ℕ) : p.R (l + 1) = p.R l + 10 * ((p.d0 : ℝ) + 1) * p.b2 := by
  unfold PathData.R
  push_cast
  ring

/-- The numerical separation `A_h < T_{l+1} - T_l - 10` of p. 44, where
`A_h = 10 R_l h + 2 R_l`. -/
theorem gap {l : ℕ} {h : ℝ} (hl : l < p.d0) (hh0 : 0 ≤ h) (hh : h ≤ p.Hmax) :
    10 * p.R l * h + 2 * p.R l + 10 < p.step := by
  have h0 := d0_pos (p := p)
  have hH : (0 : ℝ) ≤ p.Hmax := Nat.cast_nonneg _
  have hb2 := b2_pos (p := p)
  have hb2' : (100 : ℝ) ≤ p.b2 := by
    unfold PathData.b2
    linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hl' : (l : ℝ) ≤ p.d0 := by exact_mod_cast hl.le
  set X : ℝ := p.b2 * ((p.Hmax : ℝ) + 1) with hX
  have hX100 : 100 ≤ X := by
    have := mul_le_mul hb2' (by linarith : (1 : ℝ) ≤ (p.Hmax : ℝ) + 1) (by norm_num) hb2.le
    linarith
  -- upper bound for `R_l`
  have hR : p.R l ≤ 20 * (p.d0 : ℝ) ^ 2 * p.b2 := by
    have h1 : (l : ℝ) * ((p.d0 : ℝ) + 1) ≤ (p.d0 : ℝ) * (2 * (p.d0 : ℝ)) :=
      mul_le_mul hl' (by linarith) (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 10 * p.b2)
    calc p.R l = (l : ℝ) * ((p.d0 : ℝ) + 1) * (10 * p.b2) := by
          unfold PathData.R
          ring
      _ ≤ (p.d0 : ℝ) * (2 * (p.d0 : ℝ)) * (10 * p.b2) := h2
      _ = 20 * (p.d0 : ℝ) ^ 2 * p.b2 := by ring
  have hleft : 10 * p.R l * h + 2 * p.R l ≤ 200 * (p.d0 : ℝ) ^ 2 * X := by
    have h1 : 10 * h + 2 ≤ 10 * ((p.Hmax : ℝ) + 1) := by linarith
    have h2 : p.R l * (10 * h + 2) ≤ 20 * (p.d0 : ℝ) ^ 2 * p.b2 * (10 * ((p.Hmax : ℝ) + 1)) :=
      mul_le_mul hR h1 (by linarith) (by positivity)
    calc 10 * p.R l * h + 2 * p.R l = p.R l * (10 * h + 2) := by ring
      _ ≤ _ := h2
      _ = 200 * (p.d0 : ℝ) ^ 2 * X := by
        rw [hX]
        ring
  -- the step is `d₀^9 X / 2`
  have hstep : p.step = (p.d0 : ℝ) ^ 9 * X / 2 := by
    have hq0 : 2 * (p.d0 : ℝ) ≠ 0 := (mul_pos two_pos (by linarith : (0 : ℝ) < p.d0)).ne'
    unfold PathData.step PathData.b1
    rw [hX, div_eq_div_iff hq0 two_ne_zero]
    ring
  have hq7 : (1000 : ℝ) ≤ (p.d0 : ℝ) ^ 7 := by
    have h1 : (10 : ℝ) ^ 7 ≤ (p.d0 : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) h0 7
    linarith [show (1000 : ℝ) ≤ 10 ^ 7 by norm_num]
  have hq2X : 0 < (p.d0 : ℝ) ^ 2 * X :=
    mul_pos (pow_pos (by linarith) 2) (by linarith)
  have hq2 : (1 : ℝ) ≤ (p.d0 : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hXq : X ≤ (p.d0 : ℝ) ^ 2 * X := le_mul_of_one_le_left (by linarith) hq2
  have hbig : 1000 * ((p.d0 : ℝ) ^ 2 * X) ≤ (p.d0 : ℝ) ^ 9 * X := by
    calc 1000 * ((p.d0 : ℝ) ^ 2 * X) ≤ (p.d0 : ℝ) ^ 7 * ((p.d0 : ℝ) ^ 2 * X) :=
          mul_le_mul_of_nonneg_right hq7 hq2X.le
      _ = (p.d0 : ℝ) ^ 9 * X := by ring
  rw [hstep]
  have hassoc : 200 * (p.d0 : ℝ) ^ 2 * X = 200 * ((p.d0 : ℝ) ^ 2 * X) := by ring
  linarith

/-! ### Levels -/

theorem T_succ (l : ℕ) : T p G (l + 1) = T p G l + p.step := by
  unfold T
  push_cast
  ring

theorem T_le_half {l : ℕ} (hl : l ≤ p.d0) :
    T p G l ≤ ((G.col.g : ℝ) - 5 / 2) * p.b1 := by
  have h1 : (l : ℝ) ≤ p.d0 := by exact_mod_cast hl
  have h2 := mul_le_mul_of_nonneg_right h1 (step_pos (p := p)).le
  have h3 := two_d0_step (p := p)
  unfold T
  nlinarith

theorem T_le_U {l : ℕ} (hl : l ≤ p.d0) : T p G l ≤ U p G := by
  have h1 := T_le_half (G := G) hl
  have h2 := b1_pos (p := p)
  unfold U
  nlinarith

theorem base_le_T (l : ℕ) : ((G.col.g : ℝ) - 3) * p.b1 ≤ T p G l := by
  have h1 : 0 ≤ (l : ℝ) * p.step := mul_nonneg (Nat.cast_nonneg _) step_pos.le
  unfold T
  linarith

/-! ### Profiles -/

theorem prof_le {x : τ} {s : ℤ} {r : ℝ} (h0 : ((G.col.g : ℝ) - 5) * p.b1 ≤ r)
    (h : ∀ w ∈ G.W, w ≠ G.z →
      p.b1 * (p.D G.col.round w : ℝ) - p.d s (p.tag w) x ≤ r) : prof p G x s ≤ r := by
  unfold prof
  refine max'_le _ _ _ ?_
  intro y hy
  rcases mem_insert.mp hy with hy | hy
  · rw [hy]
    exact h0
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    exact h w (mem_of_mem_erase hw) (ne_of_mem_erase hw)

theorem base_le_prof (x : τ) (s : ℤ) : ((G.col.g : ℝ) - 5) * p.b1 ≤ prof p G x s :=
  le_max' _ _ (mem_insert_self _ _)

theorem term_le_prof (x : τ) (s : ℤ) {w : ℕ} (hw : w ∈ G.W) (hz : w ≠ G.z) :
    p.b1 * (p.D G.col.round w : ℝ) - p.d s (p.tag w) x ≤ prof p G x s :=
  le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨w, mem_erase.mpr ⟨hz, hw⟩, rfl⟩))

/-- Profiles are nondecreasing in depth. -/
theorem prof_mono (x : τ) {s t : ℤ} (h : s ≤ t) : prof p G x s ≤ prof p G x t :=
  prof_le (base_le_prof x t) fun w hw hz => by
    linarith [p.d_anti s t (p.tag w) x h, term_le_prof (p := p) x t hw hz]

/-- Profiles are 1-Lipschitz for the current graph distance. -/
theorem prof_lip (x y : τ) (s : ℤ) : prof p G x s ≤ prof p G y s + p.d s x y :=
  prof_le (by linarith [base_le_prof (p := p) (G := G) y s, p.d_nonneg s x y])
    fun w hw hz => by
      linarith [p.d_tri s (p.tag w) x y, term_le_prof (p := p) y s hw hz]

/-! ### The frozen pseudometrics -/

theorem dm_bdd {l : ℕ} (hl : l ≤ p.d0) (x y : τ) :
    BddAbove (Set.range fun s : ℤ => |cprof p G l x s - cprof p G l y s|) := by
  refine ⟨U p G - T p G l, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hT := T_le_U (G := G) hl
  have a1 := le_clip hT (prof p G x s)
  have a2 := clip_le (T p G l) (U p G) (prof p G x s)
  have b1 := le_clip hT (prof p G y s)
  have b2 := clip_le (T p G l) (U p G) (prof p G y s)
  exact abs_le.mpr ⟨by unfold cprof; linarith, by unfold cprof; linarith⟩

theorem le_dm {l : ℕ} (hl : l ≤ p.d0) (x y : τ) (s : ℤ) :
    |cprof p G l x s - cprof p G l y s| ≤ dm p G l x y :=
  le_ciSup (dm_bdd hl x y) s

theorem dm_le {l : ℕ} {x y : τ} {r : ℝ}
    (h : ∀ s, |cprof p G l x s - cprof p G l y s| ≤ r) : dm p G l x y ≤ r :=
  ciSup_le h

theorem dm_nonneg {l : ℕ} (hl : l ≤ p.d0) (x y : τ) : 0 ≤ dm p G l x y :=
  (abs_nonneg _).trans (le_dm hl x y 0)

theorem dm_self (l : ℕ) (x : τ) : dm p G l x x = 0 := by
  simp [dm]

theorem dm_symm (l : ℕ) (x y : τ) : dm p G l x y = dm p G l y x := by
  unfold dm
  exact iSup_congr fun s => abs_sub_comm _ _

theorem dm_tri {l : ℕ} (hl : l ≤ p.d0) (x y z : τ) :
    dm p G l x z ≤ dm p G l x y + dm p G l y z :=
  dm_le fun s => (abs_sub_le _ (cprof p G l y s) _).trans
    (add_le_add (le_dm hl x y s) (le_dm hl y z s))

/-- `d^{(l+1)} ≤ d^{(l)}`. -/
theorem dm_succ_le {l : ℕ} (hl : l + 1 ≤ p.d0) (x y : τ) :
    dm p G (l + 1) x y ≤ dm p G l x y :=
  dm_le fun s => by
    have h1 : T p G l ≤ T p G (l + 1) := by
      rw [T_succ]
      linarith [step_pos (p := p)]
    exact (clip_raise_dist h1 (T_le_U hl) _ _).trans (le_dm (by omega) x y s)

/-- If two profiles are below the clipping level at depth `s` and the graph
distance at `s` is at most `r`, their frozen distance is at most `r`: both are
clipped at every earlier depth, and the graph distance only decreases later. -/
theorem dm_le_of_low {l : ℕ} (hl : l ≤ p.d0) {x y : τ} {s : ℤ} {r : ℝ} (hr : 0 ≤ r)
    (hd : p.d s x y ≤ r) (hx : prof p G x s ≤ T p G l) (hy : prof p G y s ≤ T p G l) :
    dm p G l x y ≤ r :=
  dm_le fun t => by
    rcases le_total t s with h | h
    · have h1 := clip_eq_low (T_le_U (G := G) hl) ((prof_mono x h).trans hx)
      have h2 := clip_eq_low (T_le_U (G := G) hl) ((prof_mono y h).trans hy)
      unfold cprof
      rw [h1, h2, sub_self, abs_zero]
      exact hr
    · have h1 := p.d_anti s t x y h
      refine clip_lip hr ?_ ?_
      · linarith [prof_lip (p := p) (G := G) x y t]
      · have h2 := prof_lip (p := p) (G := G) y x t
        rw [p.d_symm t y x] at h2
        linarith

/-! ### Consequences of a marked use -/

theorem mem_of_le {s t : ℤ} (h : s ≤ t) {v : ℕ} (hv : v ∈ Icc 1 (p.size s)) :
    v ∈ Icc 1 (p.size t) := by
  rw [mem_Icc] at hv ⊢
  exact ⟨hv.1, hv.2.trans (p.size_mono h)⟩

/-- The frozen prefix consists of present vertices. -/
theorem W_subset {s : ℤ} {v : ℕ} (hc : Central p G s v) : G.W ⊆ Icc 1 (p.size s) := by
  intro w hw
  have hco := hc.cohort
  unfold GroupData.W at hw
  cases hlev : G.col.level with
  | none =>
    simp only [hlev] at hco hw
    rw [hco.1]
    exact hw
  | some e =>
    simp only [hlev] at hco hw
    rw [mem_Icc] at hw ⊢
    have h1 : (2 * G.block + 1) * 2 ^ e ≤ p.size s := by
      rw [← hco.2]
      exact Nat.div_mul_le_self _ _
    exact ⟨hw.1, by omega⟩

/-- A true rival score at a marked center is at most `(g-5) b₁`. -/
theorem prof_center {s : ℤ} {v : ℕ} (hc : Central p G s v) :
    prof p G (p.tag v) s ≤ ((G.col.g : ℝ) - 5) * p.b1 :=
  prof_le le_rfl fun w hw hz => by
    have hb := b1_pos (p := p)
    have h1 := hc.z_gap w (W_subset hc hw) hz
    have h2 : ((p.D G.col.round w : ℤ) : ℝ) -
        (⌊p.d s (p.tag w) (p.tag v) / p.b1⌋ : ℝ) ≤ (G.col.g : ℝ) - 5 := by exact_mod_cast h1
    have h3 : (⌊p.d s (p.tag w) (p.tag v) / p.b1⌋ : ℝ) * p.b1 ≤ p.d s (p.tag w) (p.tag v) :=
      (le_div_iff₀ hb).mp (Int.floor_le _)
    have h4 := mul_le_mul_of_nonneg_right h2 hb.le
    push_cast at h4
    nlinarith

/-- The true winning score at a marked center exceeds `(g-1) b₁`. -/
theorem winner_center {s : ℤ} {v : ℕ} (hc : Central p G s v) :
    ((G.col.g : ℝ) - 1) * p.b1 <
      p.b1 * (p.D G.col.round G.z : ℝ) - p.d s (p.tag G.z) (p.tag v) := by
  have hb := b1_pos (p := p)
  have h2 : ((p.D G.col.round G.z : ℤ) : ℝ) -
      (⌊p.d s (p.tag G.z) (p.tag v) / p.b1⌋ : ℝ) = (G.col.g : ℝ) := by exact_mod_cast hc.z_score
  have h3 : p.d s (p.tag G.z) (p.tag v) <
      ((⌊p.d s (p.tag G.z) (p.tag v) / p.b1⌋ : ℝ) + 1) * p.b1 :=
    (div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)
  rw [← h2]
  push_cast
  nlinarith

/-- The marked primary score is nonnegative: the center is itself a competitor. -/
theorem g_nonneg {s : ℤ} {v : ℕ} (hc : Central p G s v) : 0 ≤ G.col.g := by
  by_cases h : v = G.z
  · have h1 := hc.z_score
    rw [← h, p.d_self, zero_div, Int.floor_zero, sub_zero] at h1
    rw [← h1]
    exact Int.natCast_nonneg _
  · have h1 := hc.z_gap v hc.v_mem h
    rw [p.d_self, zero_div, Int.floor_zero, sub_zero] at h1
    have h2 : (0 : ℤ) ≤ (p.D G.col.round v : ℤ) := Int.natCast_nonneg _
    omega

theorem g2_nonneg {s : ℤ} {v : ℕ} (hc : Central p G s v) : 0 ≤ G.col.g2 := by
  by_cases h : v = G.a
  · have h1 := hc.a_score
    rw [← h, dm_self, zero_div, Int.floor_zero, sub_zero] at h1
    rw [← h1]
    exact Int.natCast_nonneg _
  · have h1 := hc.a_gap v hc.v_mem h
    rw [dm_self, zero_div, Int.floor_zero, sub_zero] at h1
    have h2 : (0 : ℤ) ≤ (p.E G.col.hround v : ℤ) := Int.natCast_nonneg _
    omega

/-- The high winner is within `(d₀+1) b₂` of every center of its group. -/
theorem high_winner_near {s : ℤ} {v : ℕ} (hc : Central p G s v) :
    dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) < ((p.d0 : ℝ) + 1) * p.b2 := by
  have hb := b2_pos (p := p)
  have h1 := hc.a_score
  have h2 := g2_nonneg hc
  have h3 : (p.E G.col.hround G.a : ℤ) ≤ (p.d0 : ℤ) := by exact_mod_cast p.E_le _ _
  have h4 : ⌊dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) / p.b2⌋ ≤ (p.d0 : ℤ) := by omega
  have h5 : (⌊dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) / p.b2⌋ : ℝ) ≤ (p.d0 : ℝ) := by
    exact_mod_cast h4
  have h6 : dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) <
      ((⌊dm p G (G.col.l + 1) (p.tag G.a) (p.tag v) / p.b2⌋ : ℝ) + 1) * p.b2 :=
    (div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)
  exact h6.trans_le (mul_le_mul_of_nonneg_right (by linarith) hb.le)

/-- Two centers of one group on a path are within `2 R_l` in the low metric:
their low balls lie in one high ball that is too small to contain both disjointly. -/
theorem centers_close {s0 s : ℤ} {v0 v : ℕ} (h0 : Central p G s0 v0) (hc : Central p G s v)
    (hs : s0 ≤ s) : dm p G G.col.l (p.tag v0) (p.tag v) ≤ 2 * p.R G.col.l := by
  have hl1 : G.col.l + 1 ≤ p.d0 := hc.l_lt
  have hl : G.col.l ≤ p.d0 := hc.l_lt.le
  have hb := b2_pos (p := p)
  have hd := d0_pos (p := p)
  have hRs := R_succ (p := p) G.col.l
  have hinc : 0 ≤ ((p.d0 : ℝ) + 1) * p.b2 := mul_nonneg (by linarith) hb.le
  -- both low balls are contained in the current high ball
  have hs0 : ball p G G.col.l (p.R G.col.l) v0 s0 ⊆
      ball p G (G.col.l + 1) (p.R (G.col.l + 1)) v s := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_of_le hs hw1, ?_⟩
    have k1 := dm_tri (G := G) hl1 (p.tag v) (p.tag G.a) (p.tag w)
    have k2 := dm_tri (G := G) hl1 (p.tag G.a) (p.tag v0) (p.tag w)
    have k3 := high_winner_near h0
    have k4 := high_winner_near hc
    rw [dm_symm] at k4
    have k5 := dm_succ_le (G := G) hl1 (p.tag v0) (p.tag w)
    rw [hRs]
    linarith
  have hs1 : ball p G G.col.l (p.R G.col.l) v s ⊆
      ball p G (G.col.l + 1) (p.R (G.col.l + 1)) v s := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨hw1, ?_⟩
    have k5 := dm_succ_le (G := G) hl1 (p.tag v) (p.tag w)
    rw [hRs]
    linarith
  -- hence they intersect
  have hne : ¬ Disjoint (ball p G G.col.l (p.R G.col.l) v0 s0)
      (ball p G G.col.l (p.R G.col.l) v s) := by
    intro hdis
    have h1 := card_le_card (union_subset hs0 hs1)
    rw [card_union_of_disjoint hdis] at h1
    have h2 : ((ball p G G.col.l (p.R G.col.l) v0 s0).card : ℝ) +
        ((ball p G G.col.l (p.R G.col.l) v s).card : ℝ) ≤
        ((ball p G (G.col.l + 1) (p.R (G.col.l + 1)) v s).card : ℝ) := by exact_mod_cast h1
    have h3 := h0.low_ge
    have h4 := hc.low_ge
    have h5 := hc.high_lt
    have h6 : (0 : ℝ) < (3 / 2 : ℝ) ^ G.col.n := by positivity
    rw [pow_succ] at h5
    linarith
  obtain ⟨w, hw0, hw1⟩ := not_disjoint_iff.mp hne
  have k0 := (mem_filter.mp hw0).2
  have k1 := (mem_filter.mp hw1).2
  rw [dm_symm] at k1
  have k2 := dm_tri (G := G) hl (p.tag v0) (p.tag w) (p.tag v)
  linarith

/-- The true rival bound of p. 44.  At an actual use, a vertex within `10 R_l h` of
a historical center has profile at most `T_l + A_h`. -/
theorem rival_bound {s0 s : ℤ} {v0 v : ℕ} (h0 : Central p G s0 v0) (hc : Central p G s v)
    (hs : s0 ≤ s) {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ p.Hmax) {b : τ}
    (hb : dm p G G.col.l b (p.tag v0) ≤ 10 * p.R G.col.l * h) :
    prof p G b s ≤ T p G G.col.l + (10 * p.R G.col.l * h + 2 * p.R G.col.l) := by
  have hl : G.col.l ≤ p.d0 := hc.l_lt.le
  have hgap := gap (p := p) hc.l_lt hh0 hh
  have hTU := T_le_U (p := p) (G := G) (l := G.col.l + 1) hc.l_lt
  rw [T_succ] at hTU
  have h1 : dm p G G.col.l b (p.tag v) ≤ 10 * p.R G.col.l * h + 2 * p.R G.col.l :=
    (dm_tri hl b (p.tag v0) (p.tag v)).trans (add_le_add hb (centers_close h0 hc hs))
  have h2 := (le_dm (G := G) hl b (p.tag v) s).trans h1
  have h3 : cprof p G G.col.l (p.tag v) s = T p G G.col.l := by
    refine clip_eq_low (T_le_U hl) ((prof_center hc).trans ?_)
    have := base_le_T (p := p) (G := G) G.col.l
    linarith [b1_pos (p := p), mul_pos (two_pos : (0 : ℝ) < 2) (b1_pos (p := p))]
  rw [h3] at h2
  have h4 := (abs_le.mp h2).2
  refine le_of_clip_le (T := T p G G.col.l) (U := U p G) ?_ (by linarith)
  unfold cprof at h4
  linarith

/-- The bound in the form used below: strictly below `T_{l+1} - 10`. -/
theorem mask_profile {s : ℤ} {v b : ℕ} (hc : Central p G s v) {h : ℝ} (hh0 : 0 ≤ h)
    (hh : h ≤ p.Hmax) (hb : InMask p G h s b) :
    prof p G (p.tag b) s < T p G (G.col.l + 1) - 10 := by
  obtain ⟨_, s0, hs0, v0, hv0, _, _, h3⟩ := hb
  have h1 := rival_bound hv0 hc hs0 hh0 hh h3
  have h2 := gap (p := p) hc.l_lt hh0 hh
  rw [T_succ]
  linarith

/-! ### Lemma 6.4 -/

/-- Inside the cohort the masks increase in depth. -/
theorem mask_mono {h : ℝ} {s t : ℤ} (hst : s ≤ t) {b : ℕ} (hb : InMask p G h s b) :
    InMask p G h t b := by
  obtain ⟨h1, s0, hs0, v0, hv0, h2, h3, h4⟩ := hb
  exact ⟨mem_of_le hst h1, s0, hs0.trans hst, v0, hv0,
    by linarith [p.d_anti s t (p.tag G.z) (p.tag b) hst], h3, h4⟩

/-- **Lemma 6.4 (1).**  At an actual use with current central vertex `v`, every
present vertex at graph distance at most `h` from `v` lies in the pad-`h` mask. -/
theorem mask_inclusion {s : ℤ} {v b : ℕ} (hc : Central p G s v) {h : ℝ} (hh1 : 1 ≤ h)
    (hh : h ≤ p.Hmax) (hb : b ∈ Icc 1 (p.size s)) (hd : p.d s (p.tag b) (p.tag v) ≤ h) :
    InMask p G h s b := by
  have hh0 : 0 ≤ h := by linarith
  have hb1 := b1_ge (p := p)
  have hv := prof_center hc
  have hbv := prof_lip (p := p) (G := G) (p.tag b) (p.tag v) s
  have hlow : ∀ l, prof p G (p.tag b) s ≤ T p G l ∧ prof p G (p.tag v) s ≤ T p G l := by
    intro l
    have h1 := base_le_T (p := p) (G := G) l
    have e : ((G.col.g : ℝ) - 5) * p.b1 = ((G.col.g : ℝ) - 3) * p.b1 - 2 * p.b1 := by ring
    constructor <;> linarith
  refine ⟨hb, s, le_rfl, v, hc, ?_, ?_, ?_⟩
  · have h1 := winner_center hc
    have h2 := p.d_tri s (p.tag G.z) (p.tag v) (p.tag b)
    rw [p.d_symm s (p.tag v) (p.tag b)] at h2
    linarith
  · exact dm_le_of_low hc.l_lt hh0 hd (hlow _).1 (hlow _).2
  · refine (dm_le_of_low hc.l_lt.le hh0 hd (hlow _).1 (hlow _).2).trans ?_
    exact le_mul_of_one_le_left hh0 (by linarith [R_ge_one (p := p) hc.l_pos])

/-- **Lemma 6.4 (2), first part.**  At an actual use every present graph neighbour of
a vertex of the pad-`h` mask belongs to the pad-`h+1` mask, if `h + 1 ≤ H_max`. -/
theorem mask_neighbor_closure {s : ℤ} {v b b' : ℕ} (hc : Central p G s v) {h : ℝ}
    (hh1 : 1 ≤ h) (hh : h + 1 ≤ p.Hmax) (hb : InMask p G h s b)
    (hb' : b' ∈ Icc 1 (p.size s)) (hd : p.d s (p.tag b) (p.tag b') ≤ 1) :
    InMask p G (h + 1) s b' := by
  have hh0 : 0 ≤ h := by linarith
  have hhH : h ≤ p.Hmax := by linarith
  have hprof := mask_profile hc hh0 hhH hb
  obtain ⟨_, s0, hs0, v0, hv0, h1, h2, h3⟩ := hb
  have hl : G.col.l ≤ p.d0 := hc.l_lt.le
  have hl1 : G.col.l + 1 ≤ p.d0 := hc.l_lt
  have hd' : p.d s (p.tag b') (p.tag b) ≤ 1 := by
    rw [p.d_symm]
    exact hd
  have hprof' := prof_lip (p := p) (G := G) (p.tag b') (p.tag b) s
  have hR := R_ge_one (p := p) hc.l_pos
  refine ⟨hb', s0, hs0, v0, hv0, ?_, ?_, ?_⟩
  · linarith [p.d_tri s (p.tag G.z) (p.tag b) (p.tag b')]
  · have k1 : dm p G (G.col.l + 1) (p.tag b') (p.tag b) ≤ 1 :=
      dm_le_of_low hl1 zero_le_one hd' (by linarith) (by linarith)
    linarith [dm_tri (G := G) hl1 (p.tag b') (p.tag b) (p.tag v0)]
  · -- the low metric is estimated separately before and after the use
    have hTU := T_le_U (p := p) (G := G) hl
    have r1 := rival_bound hv0 hc hs0 hh0 hhH h3
    have r2 := rival_bound hv0 hc hs0 (le_refl 0) (Nat.cast_nonneg _)
      (b := p.tag v0) (by rw [dm_self]; simp)
    refine dm_le fun t => ?_
    have e : 10 * p.R G.col.l * (h + 1) = 10 * p.R G.col.l * h + 10 * p.R G.col.l := by ring
    have hRh : 0 ≤ 10 * p.R G.col.l * h := mul_nonneg (by linarith) hh0
    rcases le_total t s with ht | ht
    · -- before the use both clipped profiles are close to the lower level
      have m1 := prof_mono (p := p) (G := G) (p.tag b') ht
      have m2 := prof_mono (p := p) (G := G) (p.tag v0) ht
      have lo : clip (T p G G.col.l) (U p G) (T p G G.col.l) = T p G G.col.l :=
        clip_eq_low hTU le_rfl
      have c1 := clip_le_add (T := T p G G.col.l) (U := U p G)
        (x := prof p G (p.tag b') t) (y := T p G G.col.l)
        (r := 10 * p.R G.col.l * h + 2 * p.R G.col.l + 1) (by linarith) (by linarith)
      have c2 := clip_le_add (T := T p G G.col.l) (U := U p G)
        (x := prof p G (p.tag v0) t) (y := T p G G.col.l)
        (r := 2 * p.R G.col.l) (by linarith) (by linarith)
      rw [lo] at c1 c2
      have g1 := le_clip hTU (prof p G (p.tag b') t)
      have g2 := le_clip hTU (prof p G (p.tag v0) t)
      unfold cprof
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · -- after the use the graph distance is at most one
      have k1 := p.d_anti s t (p.tag b') (p.tag b) ht
      have k2 : |cprof p G G.col.l (p.tag b') t - cprof p G G.col.l (p.tag b) t| ≤ 1 := by
        refine clip_lip zero_le_one ?_ ?_
        · linarith [prof_lip (p := p) (G := G) (p.tag b') (p.tag b) t]
        · have k3 := prof_lip (p := p) (G := G) (p.tag b) (p.tag b') t
          rw [p.d_symm t (p.tag b) (p.tag b')] at k3
          linarith
      have k4 := (le_dm (G := G) hl (p.tag b) (p.tag v0) t).trans h3
      have k5 := abs_sub_le (cprof p G G.col.l (p.tag b') t) (cprof p G G.col.l (p.tag b) t)
        (cprof p G G.col.l (p.tag v0) t)
      linarith

/-- **Lemma 6.4 (2), second part.**  A vertex admitted to a mask has, already at that
depth, graph distance at most `(d₀+1) b₁ + h` to the primary center. -/
theorem mask_short_path {s : ℤ} {b : ℕ} {h : ℝ} (hb : InMask p G h s b) :
    p.d s (p.tag G.z) (p.tag b) ≤ ((p.d0 : ℝ) + 1) * p.b1 + h := by
  obtain ⟨_, s0, _, v0, hv0, h1, _, _⟩ := hb
  have h2 : (p.D G.col.round G.z : ℝ) ≤ p.d0 := by exact_mod_cast p.D_le _ _
  have h3 : (0 : ℝ) ≤ G.col.g := by exact_mod_cast g_nonneg hv0
  have h4 := b1_pos (p := p)
  have h5 := mul_le_mul_of_nonneg_left h2 h4.le
  have h6 := mul_nonneg h3 h4.le
  nlinarith

/-- On a path, the primary winner of the group with the earlier or equal witness
belongs to the frozen prefix of the group that is used later. -/
theorem winner_in_later_prefix {G' : GroupData} {s0 u : ℤ} {v0 v : ℕ}
    (h0 : Central p G s0 v0) (hu : Central p G' u v) (hs : s0 ≤ u)
    (hcol : G.col = G'.col) : G.z ∈ G'.W := by
  have hz := mem_Icc.mp h0.z_mem
  have hsize := p.size_mono hs
  have c0 := h0.cohort
  have cu := hu.cohort
  unfold GroupData.W
  rw [← hcol] at cu ⊢
  cases hlev : G.col.level with
  | none =>
    simp only [hlev] at c0 cu ⊢
    rw [mem_Icc]
    exact ⟨hz.1, by omega⟩
  | some e =>
    simp only [hlev] at c0 cu ⊢
    have he : 0 < 2 ^ e := Nat.pos_of_ne_zero (by positivity)
    -- the blocks are ordered along the path
    have h1 : p.size s0 / 2 ^ e ≤ p.size u / 2 ^ e := Nat.div_le_div_right hsize
    have h2 : G.block ≤ G'.block := by omega
    have h3 : G.z / 2 ^ e < 2 * G'.block + 1 := by omega
    have h4 : G.z < (2 * G'.block + 1) * 2 ^ e := (Nat.div_lt_iff_lt_mul he).mp h3
    rw [mem_Icc]
    exact ⟨hz.1, by omega⟩

/-- Groups of the same colour with the same primary winner have the same block. -/
theorem same_block {G' : GroupData} {s0 s1 : ℤ} {v0 v1 : ℕ} (h0 : Central p G s0 v0)
    (h1 : Central p G' s1 v1) (hcol : G.col = G'.col) (hz : G.z = G'.z) :
    G.block = G'.block := by
  have c0 := h0.cohort
  have c1 := h1.cohort
  rw [← hcol, ← hz] at c1
  cases hlev : G.col.level with
  | none =>
    simp only [hlev] at c0 c1
    omega
  | some e =>
    simp only [hlev] at c0 c1
    omega

/-- Distinct high winners in the same frozen context force distant centers. -/
theorem centers_far {a' : ℕ} {s0 s1 : ℤ} {v0 v1 : ℕ} (h0 : Central p G s0 v0)
    (h1 : Central p { G with a := a' } s1 v1) (hs : s0 ≤ s1) (ha : G.a ≠ a') :
    4 * p.b2 < dm p G (G.col.l + 1) (p.tag v0) (p.tag v1) := by
  have hb := b2_pos (p := p)
  have k0 := h0.a_score
  have k1 : (p.E G.col.hround G.a : ℤ) -
      ⌊dm p G (G.col.l + 1) (p.tag G.a) (p.tag v1) / p.b2⌋ ≤ G.col.g2 - 5 :=
    h1.a_gap G.a (mem_of_le hs h0.a_mem) ha
  set x := dm p G (G.col.l + 1) (p.tag G.a) (p.tag v0) with hx
  set y := dm p G (G.col.l + 1) (p.tag G.a) (p.tag v1) with hy
  have k2 : ⌊x / p.b2⌋ + 5 ≤ ⌊y / p.b2⌋ := by omega
  have k3 : (⌊x / p.b2⌋ : ℝ) + 5 ≤ (⌊y / p.b2⌋ : ℝ) := by exact_mod_cast k2
  have k4 : x < ((⌊x / p.b2⌋ : ℝ) + 1) * p.b2 := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)
  have k5 : (⌊y / p.b2⌋ : ℝ) * p.b2 ≤ y := (le_div_iff₀ hb).mp (Int.floor_le _)
  have k6 := mul_le_mul_of_nonneg_right k3 hb.le
  have k7 := dm_tri (G := G) (l := G.col.l + 1) h0.l_lt (p.tag G.a) (p.tag v0) (p.tag v1)
  rw [← hx, ← hy] at k7
  nlinarith

/-- **Lemma 6.4 (3).**  Let `I ⊇ J` be overlapping cells at depths `sI ≤ sJ`, and let
`u ≥ sJ` be the depth of an actual use of `G'` below `J` (the certificate of the
finer endpoint).  If `G ≠ G'` have the same colour, vertices of their pad masks at `I`
and `J` are at graph distance greater than one at the finer cell `J`.  No later use
of `G` on this branch is required. -/
theorem mask_separation {G' : GroupData} (hne : G ≠ G') (hcol : G.col = G'.col)
    {sI sJ u : ℤ} (hIJ : sI ≤ sJ) (hJu : sJ ≤ u) {v : ℕ} (hu : Central p G' u v)
    {h h' : ℝ} (hh0 : 1 ≤ h) (hh : h ≤ p.Hmax) (hh0' : 1 ≤ h') (hh' : h' ≤ p.Hmax)
    {b b' : ℕ} (hb : InMask p G h sI b) (hb' : InMask p G' h' sJ b') :
    1 < p.d sJ (p.tag b) (p.tag b') := by
  by_contra hcon
  have hadjJ : p.d sJ (p.tag b) (p.tag b') ≤ 1 := not_lt.mp hcon
  -- the adjacency and the mask of `b'` persist to the certificate
  have hadj : p.d u (p.tag b) (p.tag b') ≤ 1 := (p.d_anti sJ u _ _ hJu).trans hadjJ
  have hbu' := mask_mono hJu hb'
  have hprof' := mask_profile hu (by linarith) hh' hbu'
  have hb1 := b1_ge (p := p)
  have hH : (0 : ℝ) ≤ p.Hmax := Nat.cast_nonneg _
  obtain ⟨_, s0, hs0, v0, hv0, w1, w2, _⟩ := hb
  by_cases hz : G.z = G'.z
  · -- the same primary winner: the whole frozen context coincides
    obtain ⟨_, s1, hs1, v1, hv1, _, w2', _⟩ := hb'
    have hblock := same_block hv0 hv1 hcol hz
    have ha : G.a ≠ G'.a := by
      intro ha
      exact hne (GroupData.ext hcol hz ha hblock)
    have hG' : G' = { G with a := G'.a } :=
      GroupData.ext hcol.symm hz.symm rfl hblock.symm
    -- metrics and profiles do not involve the high winner
    have hprofG : prof p G' = prof p G := by
      rw [hG']
      rfl
    have hTG : T p G' = T p G := by
      rw [hG']
      rfl
    have hdmG : dm p G' = dm p G := by
      rw [hG']
      rfl
    have hl : G'.col.l = G.col.l := by rw [hcol]
    have hl1 : G.col.l + 1 ≤ p.d0 := hv0.l_lt
    rw [hprofG, hTG, hl] at hprof'
    rw [hdmG, hl] at w2'
    have hfar : 4 * p.b2 < dm p G (G.col.l + 1) (p.tag v0) (p.tag v1) := by
      rcases le_total s0 s1 with hs | hs
      · have hv1' := hv1
        rw [hG'] at hv1'
        exact centers_far hv0 hv1' hs ha
      · have hG : G = { G' with a := G.a } := GroupData.ext hcol hz rfl hblock
        have hv0' := hv0
        rw [hG] at hv0'
        have k := centers_far (G := G') hv1 hv0' hs (Ne.symm ha)
        rw [hdmG, hl, dm_symm] at k
        exact k
    have hprofb := prof_lip (p := p) (G := G) (p.tag b) (p.tag b') u
    have hnear : dm p G (G.col.l + 1) (p.tag b) (p.tag b') ≤ 1 :=
      dm_le_of_low hl1 zero_le_one hadj (by linarith) (by linarith)
    have t1 := dm_tri (G := G) hl1 (p.tag v0) (p.tag b) (p.tag v1)
    have t2 := dm_tri (G := G) hl1 (p.tag b) (p.tag b') (p.tag v1)
    rw [dm_symm (G := G) (G.col.l + 1) (p.tag v0) (p.tag b)] at t1
    have hb2 := b2_ge (p := p)
    linarith
  · -- distinct primary winners: `z` is a frozen rival of `G'`
    have hW := winner_in_later_prefix hv0 hu (hs0.trans (hIJ.trans hJu)) hcol
    have k1 := term_le_prof (p := p) (G := G') (p.tag b') u hW hz
    have k2 := p.d_tri u (p.tag G.z) (p.tag b) (p.tag b')
    have k3 := p.d_anti sI u (p.tag G.z) (p.tag b) (hIJ.trans hJu)
    have k4 := T_le_half (p := p) (G := G') (l := G'.col.l + 1) hu.l_lt
    rw [← hcol] at k1 hprof' k4
    have e : ((G.col.g : ℝ) - 1) * p.b1 = ((G.col.g : ℝ) - 5 / 2) * p.b1 + 3 / 2 * p.b1 := by
      ring
    linarith

end

end OpenAI086.Manuscript.Mask

#print axioms OpenAI086.Manuscript.Mask.mask_inclusion
#print axioms OpenAI086.Manuscript.Mask.mask_neighbor_closure
#print axioms OpenAI086.Manuscript.Mask.mask_short_path
#print axioms OpenAI086.Manuscript.Mask.mask_separation
