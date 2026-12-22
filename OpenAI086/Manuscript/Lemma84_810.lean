import OpenAI086.Manuscript.Lemma85_86

/-!
# Lemmas 8.4 and 8.10 of the manuscript (pp. 67-75)

* `System` records the PRE and CURRENT graphs along one path, with exactly the
  monotonicity used in Section 8.4.  `FreqData.toSystem` constructs it from the
  actual definition (22), so these monotonicity properties are proved, not assumed.
* `HeightGood` is the property asserted by Lemma 8.3 for all but few heights; here
  it is only a definition ("height-good for the primary").
* `coherence`, `core_const`, `core_coherence`, `core_upper_density` are the four
  assertions of Lemma 8.4.
* `rep_hereditary`, `rep_mem`, `rep_nonadjacent`, `rep_separated` are the assertions
  of Lemma 8.10, the last one being (25).
-/

namespace OpenAI086.Manuscript.Components

open Finset
open scoped Classical

noncomputable section

/-! ### Components of finite graphs -/

section Graph

variable {V : Type*}

/-- Connection by edges of `A` between members of the finite list `M`. -/
def Conn (M : Finset V) (A : V → V → Prop) : V → V → Prop :=
  Relation.EqvGen fun a b => a ∈ M ∧ b ∈ M ∧ A a b

/-- The component of `m`. -/
def comp (M : Finset V) (A : V → V → Prop) (m : V) : Finset V :=
  M.filter fun x => Conn M A m x

theorem Conn.refl (M : Finset V) (A : V → V → Prop) (a : V) : Conn M A a a :=
  Relation.EqvGen.refl a

theorem Conn.symm {M : Finset V} {A : V → V → Prop} {a b : V} (h : Conn M A a b) :
    Conn M A b a := Relation.EqvGen.symm _ _ h

theorem Conn.trans {M : Finset V} {A : V → V → Prop} {a b c : V} (h : Conn M A a b)
    (h' : Conn M A b c) : Conn M A a c := Relation.EqvGen.trans _ _ _ h h'

theorem Conn.edge {M : Finset V} {A : V → V → Prop} {a b : V} (ha : a ∈ M) (hb : b ∈ M)
    (h : A a b) : Conn M A a b := Relation.EqvGen.rel _ _ ⟨ha, hb, h⟩

theorem Conn.mono {M M' : Finset V} {A A' : V → V → Prop} (hM : M ⊆ M')
    (hA : ∀ a b, A a b → A' a b) {a b : V} (h : Conn M A a b) : Conn M' A' a b := by
  unfold Conn at h ⊢
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ ⟨hM h.1, hM h.2.1, hA _ _ h.2.2⟩
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem mem_comp {M : Finset V} {A : V → V → Prop} {m x : V} :
    x ∈ comp M A m ↔ x ∈ M ∧ Conn M A m x := by
  unfold comp
  exact mem_filter

theorem self_mem_comp {M : Finset V} (A : V → V → Prop) {m : V} (hm : m ∈ M) :
    m ∈ comp M A m := mem_comp.mpr ⟨hm, Conn.refl _ _ _⟩

theorem comp_eq {M : Finset V} {A : V → V → Prop} {a b : V} (h : Conn M A a b) :
    comp M A a = comp M A b := by
  ext x
  rw [mem_comp, mem_comp]
  exact ⟨fun hx => ⟨hx.1, h.symm.trans hx.2⟩, fun hx => ⟨hx.1, h.trans hx.2⟩⟩

theorem comp_mono {M M' : Finset V} {A A' : V → V → Prop} (hM : M ⊆ M')
    (hA : ∀ a b, A a b → A' a b) (m : V) : comp M A m ⊆ comp M' A' m := by
  intro x hx
  rw [mem_comp] at hx ⊢
  exact ⟨hM hx.1, hx.2.mono hM hA⟩

end Graph

/-! ### Two counting facts -/

/-- Equal floor logarithms to base `1.1` mean a ratio smaller than `1.1`. -/
theorem flog_ratio {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : flog a = flog b) :
    10 * b < 11 * a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ((flog a : ℤ) : ℝ) ≤ Real.logb (11 / 10) a := Int.floor_le _
  have h2 : Real.logb (11 / 10) b < ((flog b : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [h] at h1
  have h3 : Real.logb (11 / 10) ((a : ℝ) * (11 / 10)) = Real.logb (11 / 10) a + 1 := by
    rw [Real.logb_mul ha'.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have h4 : Real.logb (11 / 10) (b : ℝ) < Real.logb (11 / 10) ((a : ℝ) * (11 / 10)) := by
    rw [h3]
    linarith
  have h5 : (b : ℝ) < (a : ℝ) * (11 / 10) :=
    (Real.logb_lt_logb_iff (by norm_num) hb' (by positivity)).mp h4
  have h6 : (10 : ℝ) * b < 11 * a := by linarith
  exact_mod_cast h6

theorem inter_three {α : Type*} {F A B G : Finset α} (hA : A ⊆ F) (hB : B ⊆ F)
    (hG : G ⊆ F) : A.card + B.card + G.card ≤ 2 * F.card + ((A ∩ B) ∩ G).card := by
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A ∩ B) G
  have h3 := card_le_card (union_subset hA hB)
  have h4 := card_le_card (union_subset (inter_subset_left.trans hA : A ∩ B ⊆ F) hG)
  omega

/-! ### PRE and CURRENT graphs along a path -/

/-- The two frequency graphs on the retained mode lists at each block and height. -/
structure System (Mode Prim : Type*) where
  /-- the primary to which a mode belongs -/
  prim : Mode → Prim
  /-- the list frozen for block `i` -/
  list : ℕ → Finset Mode
  /-- adjacency in PRE and CURRENT at block `i` and height `h` -/
  pre : ℕ → ℕ → Mode → Mode → Prop
  cur : ℕ → ℕ → Mode → Mode → Prop
  /-- exceptional primaries of a block -/
  exc : ℕ → Prim → Prop
  /-- the height lag `Δ` -/
  lag : ℕ
  list_mono : ∀ i j, i ≤ j → list i ⊆ list j
  pre_cur : ∀ i h a b, pre i h a b → cur i h a b
  pre_height : ∀ i h k a b, h ≤ k → pre i h a b → pre i k a b
  cur_height : ∀ i h k a b, h ≤ k → cur i h a b → cur i k a b
  pre_block : ∀ i j h a b, i ≤ j → pre i h a b → pre j h a b
  cur_block : ∀ i j h a b, i ≤ j → cur i h a b → cur j h a b

namespace System

variable {Mode Prim : Type*} (S : System Mode Prim)

/-- PRE component `E_h(m)` at block `i`. -/
def E (i h : ℕ) (m : Mode) : Finset Mode := comp (S.list i) (S.pre i h) m

/-- CURRENT component `F_h(m)` at block `i`. -/
def F (i h : ℕ) (m : Mode) : Finset Mode := comp (S.list i) (S.cur i h) m

/-- The primary labels occurring in a set of modes. -/
def prims (Q : Finset Mode) : Finset Prim := Q.image S.prim

/-- `h` is height-good for the primary `q` (the conclusion of Lemma 8.3): two of its
modes in one CURRENT component at `h` are directly adjacent in PRE at `h - Δ`. -/
def HeightGood (i h : ℕ) (q : Prim) : Prop :=
  ∀ a ∈ S.list i, ∀ b ∈ S.list i, S.prim a = q → S.prim b = q →
    Conn (S.list i) (S.cur i h) a b → a = b ∨ S.pre i (h - S.lag) a b

/-- Nonexceptional height-good primaries of the CURRENT component of `m`. -/
def goodPrims (i h : ℕ) (m : Mode) : Finset Prim :=
  (S.prims (S.F i h m)).filter fun q => ¬ S.exc i q ∧ S.HeightGood i h q

/-- A mode is good at height `h ≥ Δ`. -/
def Good (i h : ℕ) (m : Mode) : Prop :=
  S.lag ≤ h ∧ flog (S.prims (S.E i (h - S.lag) m)).card = flog (S.prims (S.F i h m)).card ∧
    9 * (S.prims (S.F i h m)).card ≤ 10 * (S.goodPrims i h m).card

/-- A core mode: at most `δ (J+1)` of its heights `0, ..., J` are bad. -/
def Core (J : ℕ) (δ : ℝ) (i : ℕ) (m : Mode) : Prop :=
  (((range (J + 1)).filter fun h => ¬ S.Good i h m).card : ℝ) ≤ δ * ((J : ℝ) + 1)

variable {S}

theorem conn_pre_cur {i j k h : ℕ} (hij : i ≤ j) (hkh : k ≤ h) {a b : Mode}
    (H : Conn (S.list i) (S.pre i k) a b) : Conn (S.list j) (S.cur j h) a b :=
  H.mono (S.list_mono i j hij) fun x y hxy =>
    S.cur_block i j h x y hij (S.pre_cur i h x y (S.pre_height i k h x y hkh hxy))

theorem conn_cur_cur {i j k h : ℕ} (hij : i ≤ j) (hkh : k ≤ h) {a b : Mode}
    (H : Conn (S.list i) (S.cur i k) a b) : Conn (S.list j) (S.cur j h) a b :=
  H.mono (S.list_mono i j hij) fun x y hxy =>
    S.cur_block i j h x y hij (S.cur_height i k h x y hkh hxy)

theorem conn_pre_pre {i j k h : ℕ} (hij : i ≤ j) (hkh : k ≤ h) {a b : Mode}
    (H : Conn (S.list i) (S.pre i k) a b) : Conn (S.list j) (S.pre j h) a b :=
  H.mono (S.list_mono i j hij) fun x y hxy =>
    S.pre_block i j h x y hij (S.pre_height i k h x y hkh hxy)

/-- The common step of Lemmas 8.4 and 8.10.  An earlier predecessor and a later good
predecessor inside one later CURRENT component, whose primary counts are comparable,
share a nonexceptional height-good primary and are therefore joined in the later PRE
graph at height `h - Δ`. -/
theorem join {i j h : ℕ} (hij : i ≤ j) {m m' : Mode} (hm : m ∈ S.list i)
    (hm' : m' ∈ S.list j) (hg : S.Good j h m')
    (hconn : Conn (S.list j) (S.cur j h) m m')
    (hcard : 10 * (S.prims (S.E j (h - S.lag) m')).card <
      11 * (S.prims (S.E i (h - S.lag) m)).card) :
    Conn (S.list j) (S.pre j (h - S.lag)) m m' := by
  obtain ⟨hlag, hflog, hdens⟩ := hg
  have hle : h - S.lag ≤ h := Nat.sub_le _ _
  -- both predecessors lie in the later CURRENT component
  have hA : S.prims (S.E i (h - S.lag) m) ⊆ S.prims (S.F j h m') := by
    refine image_subset_image fun x hx => ?_
    have hx' := mem_comp.mp hx
    exact mem_comp.mpr ⟨S.list_mono i j hij hx'.1,
      hconn.symm.trans (conn_pre_cur hij hle hx'.2)⟩
  have hB : S.prims (S.E j (h - S.lag) m') ⊆ S.prims (S.F j h m') := by
    refine image_subset_image fun x hx => ?_
    have hx' := mem_comp.mp hx
    exact mem_comp.mpr ⟨hx'.1, conn_pre_cur le_rfl hle hx'.2⟩
  have hG : S.goodPrims j h m' ⊆ S.prims (S.F j h m') := filter_subset _ _
  have hB1 : 1 ≤ (S.prims (S.E j (h - S.lag) m')).card :=
    card_pos.mpr ⟨S.prim m', mem_image_of_mem _ (self_mem_comp _ hm')⟩
  have hF1 : 1 ≤ (S.prims (S.F j h m')).card :=
    card_pos.mpr ⟨S.prim m', mem_image_of_mem _ (self_mem_comp _ hm')⟩
  have hBF := flog_ratio hB1 hF1 hflog
  have h3 := inter_three hA hB hG
  have hpos : 0 < ((S.prims (S.E i (h - S.lag) m) ∩ S.prims (S.E j (h - S.lag) m')) ∩
      S.goodPrims j h m').card := by omega
  obtain ⟨q, hq⟩ := card_pos.mp hpos
  obtain ⟨hq1, hqG⟩ := mem_inter.mp hq
  obtain ⟨hqA, hqB⟩ := mem_inter.mp hq1
  obtain ⟨a, haE, haq⟩ := mem_image.mp hqA
  obtain ⟨b, hbE, hbq⟩ := mem_image.mp hqB
  have hgood := (mem_filter.mp hqG).2.2
  have ha := mem_comp.mp haE
  have hb := mem_comp.mp hbE
  have haj : a ∈ S.list j := S.list_mono i j hij ha.1
  have hab : Conn (S.list j) (S.cur j h) a b :=
    ((conn_pre_cur hij hle ha.2).symm.trans hconn).trans (conn_pre_cur le_rfl hle hb.2)
  have hjoin : Conn (S.list j) (S.pre j (h - S.lag)) a b := by
    rcases hgood a haj b hb.1 haq hbq hab with e | e
    · rw [e]
      exact Conn.refl _ _ _
    · exact Conn.edge haj hb.1 e
  exact ((conn_pre_pre hij le_rfl ha.2).trans hjoin).trans hb.2.symm

/-! ### Lemma 8.4 -/

/-- **Lemma 8.4, first assertion.**  Good modes in one CURRENT component at height `h`
have the same PRE component at height `h - Δ`. -/
theorem coherence {i h : ℕ} {m m' : Mode} (hm : m ∈ S.list i) (hm' : m' ∈ S.list i)
    (hg : S.Good i h m) (hg' : S.Good i h m')
    (hconn : Conn (S.list i) (S.cur i h) m m') :
    S.E i (h - S.lag) m = S.E i (h - S.lag) m' := by
  refine comp_eq (join le_rfl hm hm' hg' hconn ?_)
  -- both predecessors have the floor logarithm of the common CURRENT component
  have hF : S.F i h m = S.F i h m' := comp_eq hconn
  have h1 : flog (S.prims (S.E i (h - S.lag) m)).card =
      flog (S.prims (S.E i (h - S.lag) m')).card := by
    rw [hg.2.1, hF, hg'.2.1]
  exact flog_ratio (card_pos.mpr ⟨S.prim m, mem_image_of_mem _ (self_mem_comp _ hm)⟩)
    (card_pos.mpr ⟨S.prim m', mem_image_of_mem _ (self_mem_comp _ hm')⟩) h1

/-- All data entering the good predicate agree on a common pair of components. -/
theorem good_congr {i h : ℕ} {m m' : Mode} (hE : S.E i (h - S.lag) m = S.E i (h - S.lag) m')
    (hF : S.F i h m = S.F i h m') : S.Good i h m ↔ S.Good i h m' := by
  unfold Good goodPrims
  rw [hE, hF]

/-- On a minimal PRE component all good predicates agree. -/
theorem good_const {i : ℕ} {m m' : Mode} (hconn : Conn (S.list i) (S.pre i 0) m m')
    (h : ℕ) : S.Good i h m ↔ S.Good i h m' :=
  good_congr (comp_eq (conn_pre_pre le_rfl (Nat.zero_le _) hconn))
    (comp_eq (conn_pre_cur le_rfl (Nat.zero_le _) hconn))

/-- **Lemma 8.4, second assertion.**  The core/side decision is constant on each
minimal PRE component. -/
theorem core_const {J : ℕ} {δ : ℝ} {i : ℕ} {m m' : Mode}
    (hconn : Conn (S.list i) (S.pre i 0) m m') : S.Core J δ i m ↔ S.Core J δ i m' := by
  have h : ((range (J + 1)).filter fun h => ¬ S.Good i h m) =
      (range (J + 1)).filter fun h => ¬ S.Good i h m' :=
    filter_congr fun h _ => not_congr (good_const hconn h)
  unfold Core
  rw [h]

/-- Two core modes have a common good height below `⌈4 δ J⌉`. -/
theorem exists_common_good {J : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hJ : 2 ≤ J)
    {i : ℕ} {m m' : Mode} (hc : S.Core J δ i m) (hc' : S.Core J δ i m') :
    ∃ h0 < ⌈4 * δ * J⌉₊, S.Good i h0 m ∧ S.Good i h0 m' := by
  by_contra hcon
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hK : ⌈4 * δ * J⌉₊ ≤ J := by
    have h := mul_le_mul_of_nonneg_right hδ' (by linarith : (0 : ℝ) ≤ J)
    refine Nat.ceil_le.mpr ?_
    linarith
  have hsub : range ⌈4 * δ * J⌉₊ ⊆ ((range (J + 1)).filter fun h => ¬ S.Good i h m) ∪
      (range (J + 1)).filter fun h => ¬ S.Good i h m' := by
    intro h hh
    have hh' := mem_range.mp hh
    have hr : h ∈ range (J + 1) := mem_range.mpr (by omega)
    by_cases hg : S.Good i h m
    · refine mem_union_right _ (mem_filter.mpr ⟨hr, fun hg' => hcon ⟨h, hh', hg, hg'⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hr, hg⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at h1
  have h2 : ((⌈4 * δ * J⌉₊ : ℕ) : ℝ) ≤
      (((range (J + 1)).filter fun h => ¬ S.Good i h m).card : ℝ) +
        (((range (J + 1)).filter fun h => ¬ S.Good i h m').card : ℝ) := by exact_mod_cast h1
  have h3 : 4 * δ * (J : ℝ) ≤ ((⌈4 * δ * J⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h4 := mul_le_mul_of_nonneg_left hJ' hδ.le
  unfold Core at hc hc'
  linarith

/-- **Lemma 8.4, third assertion.**  Core modes in one minimal CURRENT component have
the same PRE components at `h - Δ`, and the same good predicate, at every upper height
`h ≥ ⌈4 δ J⌉`. -/
theorem core_coherence {J : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hJ : 2 ≤ J)
    {i : ℕ} {m m' : Mode} (hm : m ∈ S.list i) (hm' : m' ∈ S.list i)
    (hc : S.Core J δ i m) (hc' : S.Core J δ i m')
    (hconn : Conn (S.list i) (S.cur i 0) m m') {h : ℕ} (hh : ⌈4 * δ * J⌉₊ ≤ h) :
    S.E i (h - S.lag) m = S.E i (h - S.lag) m' ∧ (S.Good i h m ↔ S.Good i h m') := by
  obtain ⟨h0, hh0, hg, hg'⟩ := exists_common_good hδ hδ' hJ hc hc'
  have e0 := coherence hm hm' hg hg' (conn_cur_cur le_rfl (Nat.zero_le _) hconn)
  have k0 : Conn (S.list i) (S.pre i (h0 - S.lag)) m m' := by
    have hmem : m' ∈ S.E i (h0 - S.lag) m := by
      rw [e0]
      exact self_mem_comp _ hm'
    exact (mem_comp.mp hmem).2
  have k1 : Conn (S.list i) (S.pre i (h - S.lag)) m m' :=
    conn_pre_pre le_rfl (by omega) k0
  have hE : S.E i (h - S.lag) m = S.E i (h - S.lag) m' := comp_eq k1
  exact ⟨hE, good_congr hE (comp_eq (conn_cur_cur le_rfl (Nat.zero_le _) hconn))⟩

/-- **Lemma 8.4, last assertion.**  A core mode has bad proportion at most `2 δ` in the
upper range `⌈4 δ J⌉ ≤ h ≤ J`. -/
theorem core_upper_density {J : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hJ : 2 ≤ J)
    {i : ℕ} {m : Mode} (hc : S.Core J δ i m) :
    (((Icc ⌈4 * δ * J⌉₊ J).filter fun h => ¬ S.Good i h m).card : ℝ) ≤
      2 * δ * ((Icc ⌈4 * δ * J⌉₊ J).card : ℝ) := by
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hK : ⌈4 * δ * J⌉₊ ≤ J := by
    have h := mul_le_mul_of_nonneg_right hδ' (by linarith : (0 : ℝ) ≤ J)
    refine Nat.ceil_le.mpr ?_
    linarith
  have hK' : ((⌈4 * δ * J⌉₊ : ℕ) : ℝ) < 4 * δ * J + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsub : ((Icc ⌈4 * δ * J⌉₊ J).filter fun h => ¬ S.Good i h m) ⊆
      (range (J + 1)).filter fun h => ¬ S.Good i h m := by
    intro h hh
    obtain ⟨h1, h2⟩ := mem_filter.mp hh
    have h3 := (mem_Icc.mp h1).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h2⟩
  have h1 : (((Icc ⌈4 * δ * J⌉₊ J).filter fun h => ¬ S.Good i h m).card : ℝ) ≤
      (((range (J + 1)).filter fun h => ¬ S.Good i h m).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have h2 : ((Icc ⌈4 * δ * J⌉₊ J).card : ℝ) = (J : ℝ) + 1 - ((⌈4 * δ * J⌉₊ : ℕ) : ℝ) := by
    have hK1 : ⌈4 * δ * J⌉₊ ≤ J + 1 := by omega
    rw [Nat.card_Icc, Nat.cast_sub hK1]
    push_cast
    ring
  rw [h2]
  have h3 : δ * (J : ℝ) ≤ 1 / 16 * J := mul_le_mul_of_nonneg_right hδ' (by linarith)
  have h4 : (J : ℝ) + 1 ≤ 2 * ((J : ℝ) + 1 - ((⌈4 * δ * J⌉₊ : ℕ) : ℝ)) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hδ.le
  unfold Core at hc
  linarith

/-! ### Lemma 8.10 -/

section Representatives

variable (S)

/-- The type of a good predecessor: floor logarithms of its numbers of primaries
and of modes. -/
def typ (h i : ℕ) (m : Mode) : ℤ × ℤ :=
  (flog (S.prims (S.E i (h - S.lag) m)).card, flog (S.E i (h - S.lag) m).card)

/-- Good predecessors at block `i` of a given height, type and additional selection
rule `K` (in the application: `m` is a core mode). -/
def Pred (K : ℕ → Mode → Prop) (h : ℕ) (t : ℤ × ℤ) (i : ℕ) (Q : Finset Mode) : Prop :=
  ∃ m ∈ S.list i, S.Good i h m ∧ K i m ∧ S.typ h i m = t ∧ Q = S.E i (h - S.lag) m

/-- The first block containing a predecessor of this type inside `Q`. -/
def firstBlock (K : ℕ → Mode → Prop) (h : ℕ) (t : ℤ × ℤ) (Q : Finset Mode) : ℕ :=
  sInf {i | ∃ Q', S.Pred K h t i Q' ∧ Q' ⊆ Q}

/-- The earliest predecessor of this type inside `Q`. -/
def root (K : ℕ → Mode → Prop) (h : ℕ) (t : ℤ × ℤ) (Q : Finset Mode) : Finset Mode :=
  if H : ∃ Q', S.Pred K h t (S.firstBlock K h t Q) Q' ∧ Q' ⊆ Q then H.choose else Q

/-- A fixed selection of a mode from every nonempty set of modes. -/
def pick [Nonempty Mode] (Q : Finset Mode) : Mode :=
  if H : Q.Nonempty then H.choose else Classical.arbitrary Mode

/-- The hereditary representative of a predecessor `Q`.  It depends only on data at
blocks no later than that of `Q`, so it is consistent on branching paths. -/
def rep [Nonempty Mode] (K : ℕ → Mode → Prop) (h : ℕ) (t : ℤ × ℤ) (Q : Finset Mode) : Mode :=
  pick (S.root K h t Q)

variable {S} {K : ℕ → Mode → Prop} {h : ℕ} {t : ℤ × ℤ}

theorem Pred.nonempty {i : ℕ} {Q : Finset Mode} (hQ : S.Pred K h t i Q) : Q.Nonempty := by
  obtain ⟨m, hm, _, _, _, rfl⟩ := hQ
  exact ⟨m, self_mem_comp _ hm⟩

/-- The linking principle in the proof of Lemma 8.10. -/
theorem link {i j : ℕ} (hij : i ≤ j) {m m' : Mode} (hm : m ∈ S.list i) (hm' : m' ∈ S.list j)
    (hg' : S.Good j h m') (ht : S.typ h i m = S.typ h j m')
    (hlink : ∃ x ∈ S.F i h m, ∃ y ∈ S.F j h m', x = y ∨ S.cur j h x y) :
    S.E i (h - S.lag) m ⊆ S.E j (h - S.lag) m' := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hlink
  have hx' := mem_comp.mp hx
  have hy' := mem_comp.mp hy
  have hxj : x ∈ S.list j := S.list_mono i j hij hx'.1
  have k : Conn (S.list j) (S.cur j h) x y := by
    rcases hxy with e | e
    · rw [e]
      exact Conn.refl _ _ _
    · exact Conn.edge hxj hy'.1 e
  have hconn : Conn (S.list j) (S.cur j h) m m' :=
    ((conn_cur_cur hij le_rfl hx'.2).trans k).trans hy'.2.symm
  have hfst : flog (S.prims (S.E i (h - S.lag) m)).card =
      flog (S.prims (S.E j (h - S.lag) m')).card := congrArg Prod.fst ht
  have hj := join hij hm hm' hg' hconn
    (flog_ratio (card_pos.mpr ⟨S.prim m, mem_image_of_mem _ (self_mem_comp _ hm)⟩)
      (card_pos.mpr ⟨S.prim m', mem_image_of_mem _ (self_mem_comp _ hm')⟩) hfst)
  intro z hz
  have hz' := mem_comp.mp hz
  exact mem_comp.mpr ⟨S.list_mono i j hij hz'.1,
    hj.symm.trans (conn_pre_pre hij le_rfl hz'.2)⟩

/-- Two predecessors of one type inside a third one of that type intersect: each
contains more than half of its modes. -/
theorem majority {i j k : ℕ} {Q₁ Q₂ Q : Finset Mode} (h1 : S.Pred K h t i Q₁)
    (h2 : S.Pred K h t j Q₂) (hQ : S.Pred K h t k Q) (s1 : Q₁ ⊆ Q) (s2 : Q₂ ⊆ Q) :
    ∃ x, x ∈ Q₁ ∧ x ∈ Q₂ := by
  have c1 : 1 ≤ Q₁.card := card_pos.mpr h1.nonempty
  have c2 : 1 ≤ Q₂.card := card_pos.mpr h2.nonempty
  have c : 1 ≤ Q.card := card_pos.mpr hQ.nonempty
  have hf : ∀ {i : ℕ} {Q : Finset Mode}, S.Pred K h t i Q → flog Q.card = t.2 := by
    rintro i Q ⟨m, _, _, _, ht, rfl⟩
    rw [← ht]
    rfl
  have r1 := flog_ratio c1 c ((hf h1).trans (hf hQ).symm)
  have r2 := flog_ratio c2 c ((hf h2).trans (hf hQ).symm)
  by_contra hno
  have hdis : Disjoint Q₁ Q₂ := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact hno ⟨x, hx1, hx2⟩
  have h3 := card_le_card (union_subset s1 s2)
  rw [card_union_of_disjoint hdis] at h3
  omega

/-- Intersecting predecessors are nested in block order. -/
theorem nested {i j : ℕ} (hij : i ≤ j) {Q₁ Q₂ : Finset Mode} (h1 : S.Pred K h t i Q₁)
    (h2 : S.Pred K h t j Q₂) (hx : ∃ x, x ∈ Q₁ ∧ x ∈ Q₂) : Q₁ ⊆ Q₂ := by
  obtain ⟨m, hm, _, _, ht, rfl⟩ := h1
  obtain ⟨m', hm', hg', _, ht', rfl⟩ := h2
  obtain ⟨x, hx1, hx2⟩ := hx
  have e1 := mem_comp.mp hx1
  have e2 := mem_comp.mp hx2
  refine link hij hm hm' hg' (ht.trans ht'.symm) ⟨x, ?_, x, ?_, Or.inl rfl⟩
  · exact mem_comp.mpr ⟨e1.1, conn_pre_cur le_rfl (Nat.sub_le _ _) e1.2⟩
  · exact mem_comp.mpr ⟨e2.1, conn_pre_cur le_rfl (Nat.sub_le _ _) e2.2⟩

theorem firstBlock_le {i : ℕ} {Q' Q : Finset Mode} (hQ : S.Pred K h t i Q') (hs : Q' ⊆ Q) :
    S.firstBlock K h t Q ≤ i := by
  have hmem : i ∈ {i | ∃ Q', S.Pred K h t i Q' ∧ Q' ⊆ Q} := by
    show ∃ Q', S.Pred K h t i Q' ∧ Q' ⊆ Q
    exact ⟨Q', hQ, hs⟩
  unfold firstBlock
  exact Nat.sInf_le hmem

/-- The first block is at most the own block, and it is attained. -/
theorem root_spec {i : ℕ} {Q : Finset Mode} (hQ : S.Pred K h t i Q) :
    S.firstBlock K h t Q ≤ i ∧ S.Pred K h t (S.firstBlock K h t Q) (S.root K h t Q) ∧
      S.root K h t Q ⊆ Q := by
  have hmem : i ∈ {i | ∃ Q', S.Pred K h t i Q' ∧ Q' ⊆ Q} := by
    show ∃ Q', S.Pred K h t i Q' ∧ Q' ⊆ Q
    exact ⟨Q, hQ, Subset.rfl⟩
  have H : ∃ Q', S.Pred K h t (S.firstBlock K h t Q) Q' ∧ Q' ⊆ Q := by
    unfold firstBlock
    exact Nat.sInf_mem ⟨i, hmem⟩
  have e : S.root K h t Q = H.choose := by
    unfold root
    exact dif_pos H
  rw [e]
  exact ⟨firstBlock_le hQ Subset.rfl, H.choose_spec.1, H.choose_spec.2⟩

/-- **Lemma 8.10, representatives lie in their predecessor.** -/
theorem rep_mem [Nonempty Mode] {i : ℕ} {Q : Finset Mode} (hQ : S.Pred K h t i Q) :
    S.rep K h t Q ∈ Q := by
  obtain ⟨_, h2, h3⟩ := root_spec hQ
  have hne := h2.nonempty
  have e : S.rep K h t Q = hne.choose := by
    unfold rep pick
    exact dif_pos hne
  rw [e]
  exact h3 hne.choose_spec

/-- **Lemma 8.10, heredity.**  Whenever an earlier successful predecessor of the same
type on the path is contained in the current one, its representative is inherited. -/
theorem rep_hereditary [Nonempty Mode] {i j : ℕ} (hij : i ≤ j) {Q₁ Q₂ : Finset Mode}
    (h1 : S.Pred K h t i Q₁) (h2 : S.Pred K h t j Q₂) (hsub : Q₁ ⊆ Q₂) :
    S.rep K h t Q₁ = S.rep K h t Q₂ := by
  obtain ⟨a1, a2, a3⟩ := root_spec h1
  obtain ⟨_, b2, b3⟩ := root_spec h2
  -- the first block for `Q₂` is no later than `i`
  have c1 : S.firstBlock K h t Q₂ ≤ i := firstBlock_le h1 hsub
  -- the root of `Q₂` meets `Q₁`, hence is contained in it
  have c2 : S.root K h t Q₂ ⊆ Q₁ :=
    nested c1 b2 h1 (majority b2 h1 h2 b3 hsub)
  -- so the two first blocks coincide
  have c3 : S.firstBlock K h t Q₁ ≤ S.firstBlock K h t Q₂ := firstBlock_le b2 c2
  have c4 : S.firstBlock K h t Q₂ ≤ S.firstBlock K h t Q₁ :=
    firstBlock_le a2 (a3.trans hsub)
  -- and the roots, which intersect inside `Q₁`, coincide as well
  have hx := majority a2 b2 h1 a3 c2
  have d1 := nested c3 a2 b2 hx
  have d2 := nested c4 b2 a2 (by
    obtain ⟨x, hx1, hx2⟩ := hx
    exact ⟨x, hx2, hx1⟩)
  unfold rep
  rw [Subset.antisymm d1 d2]

/-- **Lemma 8.10, nonadjacency.**  If two successful components of one type at blocks
`i ≤ j` have distinct representatives, no mode of the first equals or is
CURRENT-adjacent, in the later graph, to a mode of the second. -/
theorem rep_nonadjacent [Nonempty Mode] {i j : ℕ} (hij : i ≤ j) {m m' : Mode}
    (hm : m ∈ S.list i) (hm' : m' ∈ S.list j) (hg : S.Good i h m) (hg' : S.Good j h m')
    (hK : K i m) (hK' : K j m') (ht : S.typ h i m = t) (ht' : S.typ h j m' = t)
    (hne : S.rep K h t (S.E i (h - S.lag) m) ≠ S.rep K h t (S.E j (h - S.lag) m')) :
    ∀ x ∈ S.F i h m, ∀ y ∈ S.F j h m', x ≠ y ∧ ¬ S.cur j h x y := by
  intro x hx y hy
  have key : ¬ (x = y ∨ S.cur j h x y) := by
    intro hxy
    apply hne
    exact rep_hereditary hij ⟨m, hm, hg, hK, ht, rfl⟩ ⟨m', hm', hg', hK', ht', rfl⟩
      (link hij hm hm' hg' (ht.trans ht'.symm) ⟨x, hx, y, hy, hxy⟩)
  exact ⟨fun e => key (Or.inl e), fun e => key (Or.inr e)⟩

end Representatives

end System

/-! ### The frequency graphs (22) -/

/-- The data entering (22): affine instantaneous frequencies `ω_m(x) = a_m x + c_m`,
the horizontal vector `ϑ`, the pre-cells `J_i`, and the two thresholds
`Ξ / r_{v_b} ≤ Ξ / r_{t_b}`. -/
structure FreqData (Mode Prim : Type*) where
  prim : Mode → Prim
  list : ℕ → Finset Mode
  list_mono : ∀ i j, i ≤ j → list i ⊆ list j
  slope : Mode → ℝ
  offset : Mode → ℝ
  dim : ℕ
  theta : Fin dim → ℝ
  /-- the base `A₀ ≥ 6` of the shift bounds `E_h = A₀^(h+1)` -/
  A0 : ℕ
  A0_ge : 6 ≤ A0
  cell : ℕ → Set ℝ
  cell_anti : ∀ i j, i ≤ j → cell j ⊆ cell i
  preThr : ℕ → ℝ
  curThr : ℕ → ℝ
  thr_le : ∀ i, preThr i ≤ curThr i
  preThr_mono : ∀ i j, i ≤ j → preThr i ≤ preThr j
  curThr_mono : ∀ i j, i ≤ j → curThr i ≤ curThr j
  exc : ℕ → Prim → Prop
  lag : ℕ

namespace FreqData

variable {Mode Prim : Type*} (Φ : FreqData Mode Prim)

/-- `ω_m(x) = 2 λ_m x + γ_m`. -/
def omega (m : Mode) (x : ℝ) : ℝ := Φ.slope m * x + Φ.offset m

/-- `n · ϑ / L_h` with `L_h = 6^h`. -/
def shift (h : ℕ) (n : Fin Φ.dim → ℤ) : ℝ := (∑ k, (n k : ℝ) * Φ.theta k) / 6 ^ h

/-- Adjacency (22) with a given threshold: the supremum over the cell is at most `θ`. -/
def Adj (i h : ℕ) (θ : ℝ) (m m' : Mode) : Prop :=
  ∃ n : Fin Φ.dim → ℤ, (∀ k, |n k| ≤ (Φ.A0 : ℤ) ^ (h + 1)) ∧
    ∀ x ∈ Φ.cell i, |Φ.omega m x - Φ.omega m' x + Φ.shift h n| ≤ θ

variable {Φ}

theorem Adj.weaken {i j h : ℕ} {θ θ' : ℝ} (hij : i ≤ j) (hθ : θ ≤ θ') {m m' : Mode}
    (H : Φ.Adj i h θ m m') : Φ.Adj j h θ' m m' := by
  obtain ⟨n, hn, hx⟩ := H
  exact ⟨n, hn, fun x hxj => (hx x (Φ.cell_anti i j hij hxj)).trans hθ⟩

/-- An old witness `n` is replaced by `6 n`. -/
theorem Adj.succ {i h : ℕ} {θ : ℝ} {m m' : Mode} (H : Φ.Adj i h θ m m') :
    Φ.Adj i (h + 1) θ m m' := by
  obtain ⟨n, hn, hx⟩ := H
  refine ⟨fun k => 6 * n k, ?_, ?_⟩
  · intro k
    have hA : (6 : ℤ) ≤ (Φ.A0 : ℤ) := by exact_mod_cast Φ.A0_ge
    have hP : (0 : ℤ) ≤ (Φ.A0 : ℤ) ^ (h + 1) := by positivity
    have h1 : |6 * n k| = 6 * |n k| := by
      rw [abs_mul]
      norm_num
    calc |6 * n k| = 6 * |n k| := h1
      _ ≤ 6 * (Φ.A0 : ℤ) ^ (h + 1) := by linarith [hn k]
      _ ≤ (Φ.A0 : ℤ) * (Φ.A0 : ℤ) ^ (h + 1) := mul_le_mul_of_nonneg_right hA hP
      _ = (Φ.A0 : ℤ) ^ (h + 1 + 1) := by ring
  · have e : Φ.shift (h + 1) (fun k => 6 * n k) = Φ.shift h n := by
      unfold shift
      have h6 : (6 : ℝ) ^ h ≠ 0 := by positivity
      have h6' : (6 : ℝ) ^ (h + 1) ≠ 0 := by positivity
      rw [div_eq_div_iff h6' h6, sum_mul, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    intro x hxi
    rw [e]
    exact hx x hxi

theorem Adj.height {i h k : ℕ} {θ : ℝ} (hhk : h ≤ k) {m m' : Mode} (H : Φ.Adj i h θ m m') :
    Φ.Adj i k θ m m' := by
  induction k, hhk using Nat.le_induction with
  | base => exact H
  | succ k _ ih => exact ih.succ

variable (Φ)

/-- The PRE and CURRENT graphs of (22) satisfy all structural hypotheses. -/
def toSystem : System Mode Prim where
  prim := Φ.prim
  list := Φ.list
  pre := fun i h => Φ.Adj i h (Φ.preThr i)
  cur := fun i h => Φ.Adj i h (Φ.curThr i)
  exc := Φ.exc
  lag := Φ.lag
  list_mono := Φ.list_mono
  pre_cur := fun i _ _ _ H => H.weaken le_rfl (Φ.thr_le i)
  pre_height := fun _ _ _ _ _ hk H => H.height hk
  cur_height := fun _ _ _ _ _ hk H => H.height hk
  pre_block := fun i j _ _ _ hij H => H.weaken hij (Φ.preThr_mono i j hij)
  cur_block := fun i j _ _ _ hij H => H.weaken hij (Φ.curThr_mono i j hij)

variable {Φ}

/-- **Equation (25).**  Let `a, a'` be nonadjacent in the later CURRENT graph, whose
threshold is `Ξ / r`, and let the slope difference vary by at most `Ξ / (2 r)` on the
later pre-cell.  At a common point `x` of actual cells of lengths at least `r`, all
admissible shifts are separated by `(Ξ/2) max(|I|⁻¹, |I'|⁻¹)`. -/
theorem rep_separated {j h : ℕ} {a a' : Mode} {Xi r lenI lenI' : ℝ} (hXi : 0 ≤ Xi)
    (hr : 0 < r) (hthr : Φ.curThr j = Xi / r) (hI : r ≤ lenI) (hI' : r ≤ lenI')
    (hna : ¬ Φ.toSystem.cur j h a a') {x : ℝ}
    (hosc : ∀ y ∈ Φ.cell j,
      |(Φ.omega a y - Φ.omega a' y) - (Φ.omega a x - Φ.omega a' x)| ≤ Xi / r / 2)
    (n : Fin Φ.dim → ℤ) (hn : ∀ k, |n k| ≤ (Φ.A0 : ℤ) ^ (h + 1)) :
    Xi / 2 * max lenI⁻¹ lenI'⁻¹ < |Φ.omega a x - Φ.omega a' x + Φ.shift h n| := by
  -- nonadjacency gives a point where the shifted difference exceeds the threshold
  have h1 : ∃ y ∈ Φ.cell j, Xi / r < |Φ.omega a y - Φ.omega a' y + Φ.shift h n| := by
    by_contra hcon
    apply hna
    show Φ.Adj j h (Φ.curThr j) a a'
    refine ⟨n, hn, fun y hy => ?_⟩
    rw [hthr]
    by_contra hlt
    exact hcon ⟨y, hy, not_le.mp hlt⟩
  obtain ⟨y, hy, hy'⟩ := h1
  have h2 := hosc y hy
  have h3 : |Φ.omega a y - Φ.omega a' y + Φ.shift h n| ≤
      |(Φ.omega a y - Φ.omega a' y) - (Φ.omega a x - Φ.omega a' x)| +
        |Φ.omega a x - Φ.omega a' x + Φ.shift h n| := by
    have h := abs_add_le ((Φ.omega a y - Φ.omega a' y) - (Φ.omega a x - Φ.omega a' x))
      (Φ.omega a x - Φ.omega a' x + Φ.shift h n)
    have e : (Φ.omega a y - Φ.omega a' y) - (Φ.omega a x - Φ.omega a' x) +
        (Φ.omega a x - Φ.omega a' x + Φ.shift h n) =
        Φ.omega a y - Φ.omega a' y + Φ.shift h n := by ring
    rwa [e] at h
  have h4 : max lenI⁻¹ lenI'⁻¹ ≤ r⁻¹ :=
    max_le (inv_anti₀ hr hI) (inv_anti₀ hr hI')
  have h5 : Xi / 2 * max lenI⁻¹ lenI'⁻¹ ≤ Xi / 2 * r⁻¹ :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : Xi / 2 * r⁻¹ = Xi / r / 2 := by
    rw [div_eq_mul_inv Xi r]
    ring
  linarith

end FreqData

end

end OpenAI086.Manuscript.Components

#print axioms OpenAI086.Manuscript.Components.System.coherence
#print axioms OpenAI086.Manuscript.Components.System.core_const
#print axioms OpenAI086.Manuscript.Components.System.core_coherence
#print axioms OpenAI086.Manuscript.Components.System.core_upper_density
#print axioms OpenAI086.Manuscript.Components.System.rep_mem
#print axioms OpenAI086.Manuscript.Components.System.rep_hereditary
#print axioms OpenAI086.Manuscript.Components.System.rep_nonadjacent
#print axioms OpenAI086.Manuscript.Components.FreqData.rep_separated
