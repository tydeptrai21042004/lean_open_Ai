import OpenAI086.Manuscript.Lemma82
import OpenAI086.Manuscript.Lemma83
import OpenAI086.Manuscript.Lemma84_810

/-!
# Lemma 8.3 of the manuscript, full statement (pp. 68-69)

`height_stabilization`: for a nonexceptional primary, all but
`R (dim (θ_v,ϑ) + dim ϑ + 1)` heights `h ≤ J` are height-good, in the sense of
`System.HeightGood` for the actual graphs (22).

The hypotheses are the data of equation (21), the gap (23) and explicit parameter
inequalities, all of the kind chosen on pp. 66-67.  The Cramer bound that was an
assumption of `Stab.descent` is supplied by `Cramer.bounded_combination`.
-/

namespace OpenAI086.Manuscript.Stab

open Finset Cramer Tiny Components
open scoped Classical

noncomputable section

/-! ### Coordinates of the parameter space `(θ_v, ϑ)` -/

section Coordinates

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The coordinates of a pair. -/
def joint (ι κ : Type*) : ((ι → ℚ) × (κ → ℚ)) →ₗ[ℚ] (ι ⊕ κ → ℚ) where
  toFun p := Sum.elim p.1 p.2
  map_add' p q := by
    funext i
    rcases i with i | i <;> rfl
  map_smul' c p := by
    funext i
    rcases i with i | i <;> rfl

theorem joint_injective : Function.Injective (joint ι κ) := by
  intro p q h
  refine Prod.ext ?_ ?_
  · funext i
    exact congrFun h (Sum.inl i)
  · funext i
    exact congrFun h (Sum.inr i)

theorem ev_joint (θ : ι → ℝ) (ϑ : κ → ℝ) (p : (ι → ℚ) × (κ → ℚ)) :
    ev (Sum.elim θ ϑ) (joint ι κ p) =
      ∑ i, (p.1 i : ℝ) * θ i + ∑ k, (p.2 k : ℝ) * ϑ k := by
  unfold ev
  rw [Fintype.sum_sum_type]
  rfl

/-- `CramerExp` holds with the explicit constant. -/
theorem cramerExp_of_height {D C : ℕ} (hD : 1 ≤ D)
    (hC : cst (Fintype.card (ι ⊕ κ)) D ≤ C) (S : Set ((ι → ℚ) × (κ → ℚ)))
    (hS : ∀ v ∈ S, VH D (joint ι κ v)) {a : (ι → ℚ) × (κ → ℚ)} (ha : VH D (joint ι κ a))
    (haS : a ∈ Submodule.span ℚ S) :
    CramerExp S a (Fintype.card (ι ⊕ κ)) (C : ℚ) := by
  obtain ⟨n, v, b, q, c, h1, h2, h3, h4, h5, h6, h7⟩ :=
    bounded_combination (joint ι κ) joint_injective hD S hS ha haS
  have hC' : (cst (Fintype.card (ι ⊕ κ)) D : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC
  have h5' : (q : ℚ) ≤ (C : ℚ) := by exact_mod_cast h5.trans hC
  exact ⟨n, v, b, q, c, h1, h2, h3, h4, h5', h6, fun j => (h7 j).trans hC'⟩

/-- Heights of `a + (0, m / 6^h)`. -/
theorem shifted_height {D H h M : ℕ} (hD : 1 ≤ D) {a : (ι → ℚ) × (κ → ℚ)}
    (ha : VH D (joint ι κ a)) {m : κ → ℤ} (hm : ∀ k, |m k| ≤ (M : ℤ))
    (hH : D * 6 ^ h + D * M ≤ H) :
    VH H (joint ι κ (a + hor ι κ (((6 : ℚ) ^ h)⁻¹ • ic m))) := by
  have h6 : 1 ≤ 6 ^ h := Nat.one_le_pow _ _ (by norm_num)
  have hDH : D ≤ H := by
    have h1 : D * 1 ≤ D * 6 ^ h := Nat.mul_le_mul_left _ h6
    omega
  intro i
  rcases i with i | k
  · have e : joint ι κ (a + hor ι κ (((6 : ℚ) ^ h)⁻¹ • ic m)) (Sum.inl i) =
        joint ι κ a (Sum.inl i) := by
      show a.1 i + 0 = a.1 i
      exact add_zero _
    rw [e]
    exact (ha (Sum.inl i)).mono hDH
  · obtain ⟨x, q, hq0, hqD, hxD, hxq⟩ := ha (Sum.inr k)
    have e : joint ι κ (a + hor ι κ (((6 : ℚ) ^ h)⁻¹ • ic m)) (Sum.inr k) =
        joint ι κ a (Sum.inr k) + ((6 : ℚ) ^ h)⁻¹ * (m k : ℚ) := rfl
    have hq : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
    have h6q : (6 : ℚ) ^ h ≠ 0 := pow_ne_zero _ (by norm_num)
    refine ⟨x * 6 ^ h + m k * q, q * 6 ^ h, Nat.mul_pos hq0 h6, ?_, ?_, ?_⟩
    · have h1 : q * 6 ^ h ≤ D * 6 ^ h := Nat.mul_le_mul_right _ hqD
      omega
    · have p1 : |x * 6 ^ h| ≤ (D : ℤ) * 6 ^ h := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 6 ^ h)]
        exact mul_le_mul_of_nonneg_right hxD (by positivity)
      have hqD' : (q : ℤ) ≤ (D : ℤ) := by exact_mod_cast hqD
      have p2 : |m k * (q : ℤ)| ≤ (M : ℤ) * (D : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
        exact mul_le_mul (hm k) hqD' (Int.natCast_nonneg q) (Int.natCast_nonneg M)
      have p3 : (D : ℤ) * 6 ^ h + (D : ℤ) * (M : ℤ) ≤ (H : ℤ) := by exact_mod_cast hH
      have p4 := abs_add_le (x * 6 ^ h) (m k * (q : ℤ))
      linarith
    · rw [e, hxq]
      push_cast
      rw [eq_div_iff (mul_ne_zero hq h6q)]
      have a1 : (x : ℚ) / (q : ℚ) * (q : ℚ) = (x : ℚ) := div_mul_cancel₀ _ hq
      have a2 : ((6 : ℚ) ^ h)⁻¹ * (6 : ℚ) ^ h = 1 := inv_mul_cancel₀ h6q
      linear_combination (6 : ℚ) ^ h * a1 + (m k : ℚ) * (q : ℚ) * a2

end Coordinates

/-! ### Summing edge witnesses along a simple path -/

section Paths

variable {Mode Prim : Type*} {Φ : FreqData Mode Prim}

theorem shift_neg (h : ℕ) (n : Fin Φ.dim → ℤ) : Φ.shift h (fun k => -n k) = -Φ.shift h n := by
  unfold FreqData.shift
  rw [← neg_div, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem shift_add (h : ℕ) (n n' : Fin Φ.dim → ℤ) :
    Φ.shift h (fun k => n k + n' k) = Φ.shift h n + Φ.shift h n' := by
  unfold FreqData.shift
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem shift_zero (h : ℕ) : Φ.shift h (fun _ => 0) = 0 := by
  unfold FreqData.shift
  simp

/-- Adjacency (22) is symmetric. -/
theorem adj_symm {i h : ℕ} {θ : ℝ} {m m' : Mode} (H : Φ.Adj i h θ m m') :
    Φ.Adj i h θ m' m := by
  obtain ⟨n, hn, hx⟩ := H
  refine ⟨fun k => -n k, fun k => ?_, fun x hxi => ?_⟩
  · show |-n k| ≤ _
    rw [abs_neg]
    exact hn k
  · have e : Φ.omega m' x - Φ.omega m x + Φ.shift h (fun k => -n k) =
        -(Φ.omega m x - Φ.omega m' x + Φ.shift h n) := by
      rw [shift_neg]
      ring
    rw [e, abs_neg]
    exact hx x hxi

/-- The simple graph of edges inside the list `M`. -/
def edgeGraph (Φ : FreqData Mode Prim) (M : Finset Mode) (i h : ℕ) (θ : ℝ) : SimpleGraph Mode :=
  SimpleGraph.fromRel fun a b => a ∈ M ∧ b ∈ M ∧ Φ.Adj i h θ a b

theorem edgeGraph_adj {M : Finset Mode} {i h : ℕ} {θ : ℝ} {a b : Mode}
    (H : (edgeGraph Φ M i h θ).Adj a b) : a ∈ M ∧ b ∈ M ∧ Φ.Adj i h θ a b := by
  rcases ((SimpleGraph.fromRel_adj _ a b).mp H).2 with h | h
  · exact h
  · exact ⟨h.2.1, h.1, adj_symm h.2.2⟩

theorem conn_reachable {M : Finset Mode} {i h : ℕ} {θ : ℝ} {a b : Mode}
    (H : Conn M (Φ.Adj i h θ) a b) : (edgeGraph Φ M i h θ).Reachable a b := by
  unfold Conn at H
  induction H with
  | rel x y hxy =>
    by_cases e : x = y
    · subst e
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ x y).mpr ⟨e, Or.inl hxy⟩)
  | refl x => exact SimpleGraph.Reachable.refl x
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Along a walk of length `ℓ` the witnesses add up to one witness of size `ℓ E_h`. -/
theorem walk_sum {M : Finset Mode} {i h : ℕ} {θ : ℝ} {a b : Mode}
    (w : (edgeGraph Φ M i h θ).Walk a b) : a ∈ M →
    (∀ x ∈ w.support, x ∈ M) ∧ ∃ n : Fin Φ.dim → ℤ,
      (∀ k, |n k| ≤ (w.length : ℤ) * (Φ.A0 : ℤ) ^ (h + 1)) ∧
      ∀ x ∈ Φ.cell i, |Φ.omega a x - Φ.omega b x + Φ.shift h n| ≤ (w.length : ℝ) * θ := by
  induction w with
  | nil =>
    intro ha
    refine ⟨fun x hx => ?_, fun _ => 0, fun k => ?_, fun x _ => ?_⟩
    · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      rw [hx]
      exact ha
    · simp
    · rw [shift_zero, sub_self, add_zero, abs_zero, SimpleGraph.Walk.length_nil]
      simp
  | cons hadj p ih =>
    intro ha
    obtain ⟨_, hv, n1, hn1, hx1⟩ := edgeGraph_adj hadj
    obtain ⟨hs, n2, hn2, hx2⟩ := ih hv
    refine ⟨fun x hx => ?_, fun k => n1 k + n2 k, fun k => ?_, fun x hxi => ?_⟩
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]
        exact ha
      · exact hs x hx
    · rw [SimpleGraph.Walk.length_cons]
      push_cast
      have h1 := abs_add_le (n1 k) (n2 k)
      have h2 := hn1 k
      have h3 := hn2 k
      linarith
    · rw [SimpleGraph.Walk.length_cons, shift_add]
      push_cast
      have h2 := hx1 x hxi
      have h3 := hx2 x hxi
      have h1 := (abs_add_le _ _).trans (add_le_add h2 h3)
      refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (by ring)))
      congr 1
      ring

/-- Two connected modes have a total witness of size `D E_h`, where `D` bounds the
number of modes in the list. -/
theorem connected_witness {M : Finset Mode} {i h D : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hM : M.card ≤ D) {a b : Mode} (ha : a ∈ M) (H : Conn M (Φ.Adj i h θ) a b) :
    ∃ n : Fin Φ.dim → ℤ, (∀ k, |n k| ≤ (D : ℤ) * (Φ.A0 : ℤ) ^ (h + 1)) ∧
      ∀ x ∈ Φ.cell i, |Φ.omega a x - Φ.omega b x + Φ.shift h n| ≤ (D : ℝ) * θ := by
  obtain ⟨w, hw⟩ := (conn_reachable H).exists_isPath
  obtain ⟨hs, n, hn, hx⟩ := walk_sum w ha
  have hlen : w.length ≤ D := by
    have h1 : w.support.toFinset ⊆ M := fun x hx => hs x (List.mem_toFinset.mp hx)
    have h2 := card_le_card h1
    rw [List.toFinset_card_of_nodup hw.support_nodup, SimpleGraph.Walk.length_support] at h2
    omega
  have hlen1 : (w.length : ℤ) ≤ (D : ℤ) := by exact_mod_cast hlen
  have hlen2 : (w.length : ℝ) ≤ (D : ℝ) := by exact_mod_cast hlen
  exact ⟨n, fun k => (hn k).trans (mul_le_mul_of_nonneg_right hlen1 (by positivity)),
    fun x hxi => (hx x hxi).trans (mul_le_mul_of_nonneg_right hlen2 hθ)⟩

end Paths

/-! ### The final statement -/

variable {Mode Prim ι : Type*} [Fintype ι]

/-- The data of one primary at one block: (21), its gap (23), and the thresholds. -/
structure PrimaryBlock (Φ : FreqData Mode Prim) (ι : Type*) [Fintype ι] (i : ℕ) (q : Prim)
    (D H : ℕ) (Xi T rv rt : ℝ) where
  /-- horizontal vector of the primary's vertex -/
  θv : ι → ℝ
  /-- all its modes have one effective quadratic coefficient -/
  slope_eq : ∀ m ∈ Φ.list i, ∀ m' ∈ Φ.list i, Φ.prim m = q → Φ.prim m' = q →
    Φ.slope m = Φ.slope m'
  /-- equation (21) -/
  offset_eq : ∀ m ∈ Φ.list i, ∀ m' ∈ Φ.list i, Φ.prim m = q → Φ.prim m' = q →
    ∃ a : (ι → ℚ) × (Fin Φ.dim → ℚ), VH D (joint ι (Fin Φ.dim) a) ∧
      Φ.offset m - Φ.offset m' = ev (Sum.elim θv Φ.theta) (joint ι (Fin Φ.dim) a)
  /-- nonexceptional block -/
  gap : Gap H T rv rt (Sum.elim θv Φ.theta)
  rt_pos : 0 < rt
  rt_le : rt ≤ rv
  pre_eq : Φ.preThr i = Xi / rv
  cur_eq : Φ.curThr i = Xi / rt
  cell_ne : (Φ.cell i).Nonempty

/-- Evaluation of a shifted vector. -/
theorem ev_shifted (Φ : FreqData Mode Prim) (θv : ι → ℝ) (a : (ι → ℚ) × (Fin Φ.dim → ℚ))
    (h : ℕ) (m : Fin Φ.dim → ℤ) :
    ev (Sum.elim θv Φ.theta) (joint ι (Fin Φ.dim)
      (a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m))) =
      ev (Sum.elim θv Φ.theta) (joint ι (Fin Φ.dim) a) + Φ.shift h m := by
  rw [ev_joint, ev_joint]
  have e1 : ∀ j, (a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m)).1 j = a.1 j :=
    fun j => add_zero _
  have e2 : ∀ k, (a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m)).2 k =
      a.2 k + ((6 : ℚ) ^ h)⁻¹ * (m k : ℚ) := fun k => rfl
  have e3 : ∑ k, (((a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m)).2 k : ℚ) : ℝ) * Φ.theta k =
      ∑ k, (a.2 k : ℝ) * Φ.theta k + Φ.shift h m := by
    unfold FreqData.shift
    rw [sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [e2 k]
    push_cast
    rw [div_eq_mul_inv]
    ring
  have e4 : ∑ j, (((a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m)).1 j : ℚ) : ℝ) * θv j =
      ∑ j, (a.1 j : ℝ) * θv j := sum_congr rfl fun j _ => by rw [e1 j]
  rw [e4, e3]
  ring

/-- **Lemma 8.3 (Height stabilization).** -/
theorem height_stabilization (Φ : FreqData Mode Prim) {i : ℕ} {q : Prim} {D H C J R : ℕ}
    {Xi T rv rt : ℝ} (B : PrimaryBlock Φ ι i q D H Xi T rv rt)
    (hD : 1 ≤ D) (hXi : 1 ≤ Xi) (hlist : (Φ.list i).card ≤ D)
    -- the lag and the choice `R > log₂ C + Δ`
    (hlag : Φ.lag < R) (hCR : C < 2 ^ (R - Φ.lag))
    -- the constant `C_*`
    (hC : cst (Fintype.card (ι ⊕ Fin Φ.dim)) D ≤ C) (hC1 : Fintype.card (ι ⊕ Fin Φ.dim) + 1 ≤ C)
    -- `A₀` is large
    (hA0 : 2 * 6 ^ R * (Fintype.card (ι ⊕ Fin Φ.dim) * (C ^ 3 * D)) ≤ Φ.A0)
    -- the rational height `H` and the gap factor `T`
    (hH : D * 6 ^ J + D * (D * Φ.A0 ^ (J + 1)) ≤ H)
    (hT : sepC (ι ⊕ Fin Φ.dim) H ≤ T) (hT2 : (D : ℝ) * Xi < T) :
    (Set.ncard {h | h ≤ J ∧ ¬ Φ.toSystem.HeightGood i h q} : ℝ) ≤
      (R : ℝ) * ((Fintype.card ι : ℝ) + Φ.dim + Φ.dim + 1) := by
  -- notation
  set d := Fintype.card (ι ⊕ Fin Φ.dim) with hd
  let K := tinySpan (joint ι (Fin Φ.dim)) H T rv (Sum.elim B.θv Φ.theta)
  let 𝒬 : Set ((ι → ℚ) × (Fin Φ.dim → ℚ)) := {p | VH D (joint ι (Fin Φ.dim) p)}
  let E : ℕ → ℚ := fun h => (Φ.A0 : ℚ) ^ (h + 1)
  let Z : ℕ → ℚ := fun h => (D : ℚ) * E h
  let Bd : ℕ → ℚ := fun h => (C : ℚ) ^ 3 * Z h
  have hrv0 : 0 < rv := B.rt_pos.trans_le B.rt_le
  have hD1 : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  have hDr : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDX : 1 ≤ (D : ℝ) * Xi := one_le_mul_of_one_le_of_one_le hDr hXi
  have hT0 : 0 < T := by linarith
  have hA6 : (6 : ℚ) ≤ (Φ.A0 : ℚ) := by exact_mod_cast Φ.A0_ge
  have hA1 : 1 ≤ Φ.A0 := le_trans (by norm_num) Φ.A0_ge
  have hE0 : ∀ h, 0 < E h := fun h => pow_pos (by linarith) _
  have hZ0 : ∀ h, 0 ≤ Z h := fun h => mul_nonneg (by linarith) (hE0 h).le
  have hBd0 : ∀ h, 0 ≤ Bd h := fun h => by
    show (0 : ℚ) ≤ (C : ℚ) ^ 3 * Z h
    exact mul_nonneg (by positivity) (hZ0 h)
  have hC1' : (d : ℚ) + 1 ≤ (C : ℚ) := by exact_mod_cast hC1
  have hd0 : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg _
  have hC0 : (1 : ℚ) ≤ (C : ℚ) := by linarith
  have hH1 : 1 ≤ H := by
    have h1 : 1 ≤ D * 6 ^ J := Nat.mul_pos hD (Nat.pos_of_ne_zero (by positivity))
    omega
  have hEadd : ∀ r s, E (r + s) = (Φ.A0 : ℚ) ^ s * E r := by
    intro r s
    show (Φ.A0 : ℚ) ^ (r + s + 1) = (Φ.A0 : ℚ) ^ s * (Φ.A0 : ℚ) ^ (r + 1)
    rw [← pow_add]
    congr 1
    omega
  -- heights of the shifted vectors
  have hheight : ∀ h ≤ J, ∀ a ∈ 𝒬, ∀ m : Fin Φ.dim → ℤ,
      (∀ k, |m k| ≤ (D : ℤ) * (Φ.A0 : ℤ) ^ (h + 1)) →
      VH H (joint ι (Fin Φ.dim) (a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ h)⁻¹ • ic m))) := by
    intro h hh a ha m hm
    refine shifted_height (M := D * Φ.A0 ^ (h + 1)) hD ha (fun k => ?_) ?_
    · have h1 := hm k
      push_cast
      exact h1
    · have h1 : 6 ^ h ≤ 6 ^ J := Nat.pow_le_pow_right (by norm_num) hh
      have h2 : Φ.A0 ^ (h + 1) ≤ Φ.A0 ^ (J + 1) := Nat.pow_le_pow_right hA1 (by omega)
      have h3 := Nat.mul_le_mul_left D h1
      have h4 := Nat.mul_le_mul_left D (Nat.mul_le_mul_left D h2)
      omega
  -- parameter inequalities for the descent
  have hBsize : ∀ r, (C : ℚ) * Z (r + R) + 6 ^ R * ((d : ℚ) * (C * C * Z r)) ≤ Bd (r + R) := by
    intro r
    have h1 : (6 : ℚ) ^ R * Z r ≤ Z (r + R) := by
      show (6 : ℚ) ^ R * ((D : ℚ) * E r) ≤ (D : ℚ) * E (r + R)
      rw [hEadd r R]
      have h2 : (6 : ℚ) ^ R ≤ (Φ.A0 : ℚ) ^ R := pow_le_pow_left₀ (by norm_num) hA6 R
      have h3 := mul_le_mul_of_nonneg_right h2 (hZ0 r)
      calc (6 : ℚ) ^ R * ((D : ℚ) * E r) ≤ (Φ.A0 : ℚ) ^ R * ((D : ℚ) * E r) := h3
        _ = (D : ℚ) * ((Φ.A0 : ℚ) ^ R * E r) := by ring
    have h4 : 0 ≤ (d : ℚ) * (C * C) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h1 h4
    have h6 : (C : ℚ) + (d : ℚ) * (C * C) ≤ (C : ℚ) ^ 3 := by
      have k1 : (d : ℚ) * (C * C) ≤ ((C : ℚ) - 1) * (C * C) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have k2 : (C : ℚ) * 1 ≤ C * C := mul_le_mul_of_nonneg_left hC0 (by linarith)
      nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 (hZ0 (r + R))
    show _ ≤ (C : ℚ) ^ 3 * Z (r + R)
    calc (C : ℚ) * Z (r + R) + 6 ^ R * ((d : ℚ) * (C * C * Z r))
        = (C : ℚ) * Z (r + R) + (d : ℚ) * (C * C) * (6 ^ R * Z r) := by ring
      _ ≤ (C : ℚ) * Z (r + R) + (d : ℚ) * (C * C) * Z (r + R) := by linarith
      _ = ((C : ℚ) + (d : ℚ) * (C * C)) * Z (r + R) := by ring
      _ ≤ _ := h7
  have hEsize : ∀ r, (6 : ℚ) ^ (R - Φ.lag) * ((d : ℚ) * (C * Z r)) +
      (Fintype.card (Fin Φ.dim) : ℚ) * Bd r ≤ E (r + R - Φ.lag) := by
    intro r
    have hκ : (Fintype.card (Fin Φ.dim) : ℚ) ≤ (d : ℚ) := by
      have h1 : Fintype.card (Fin Φ.dim) ≤ d := by
        rw [hd, Fintype.card_sum]
        omega
      exact_mod_cast h1
    have e0 : r + R - Φ.lag = r + (R - Φ.lag) := by omega
    rw [e0, hEadd r (R - Φ.lag)]
    -- both terms are at most `6^R d C³ D E_r`
    have h6R : (6 : ℚ) ^ (R - Φ.lag) ≤ 6 ^ R := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have h6R1 : (1 : ℚ) ≤ 6 ^ R := one_le_pow₀ (by norm_num)
    have hC3 : (C : ℚ) ≤ (C : ℚ) ^ 3 := le_self_pow₀ hC0 (by norm_num)
    have hC30 : (0 : ℚ) ≤ (C : ℚ) ^ 3 := by positivity
    have t1 : (6 : ℚ) ^ (R - Φ.lag) * ((d : ℚ) * (C * Z r)) ≤
        6 ^ R * ((d : ℚ) * (C ^ 3 * Z r)) := by
      refine mul_le_mul h6R ?_ ?_ (by positivity)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC3 (hZ0 r)) hd0
      · exact mul_nonneg hd0 (mul_nonneg (by linarith) (hZ0 r))
    have t2 : (Fintype.card (Fin Φ.dim) : ℚ) * Bd r ≤ 6 ^ R * ((d : ℚ) * (C ^ 3 * Z r)) := by
      have h0 : 0 ≤ (C : ℚ) ^ 3 * Z r := mul_nonneg hC30 (hZ0 r)
      calc (Fintype.card (Fin Φ.dim) : ℚ) * Bd r ≤ (d : ℚ) * (C ^ 3 * Z r) :=
            mul_le_mul_of_nonneg_right hκ h0
        _ ≤ 6 ^ R * ((d : ℚ) * (C ^ 3 * Z r)) :=
            le_mul_of_one_le_left (mul_nonneg hd0 h0) h6R1
    have hA0' : 2 * (6 : ℚ) ^ R * ((d : ℚ) * ((C : ℚ) ^ 3 * D)) ≤ (Φ.A0 : ℚ) := by
      exact_mod_cast hA0
    have t3 : (Φ.A0 : ℚ) ≤ (Φ.A0 : ℚ) ^ (R - Φ.lag) :=
      le_self_pow₀ (by linarith) (by omega)
    have t4 := mul_le_mul_of_nonneg_right (hA0'.trans t3) (hE0 r).le
    calc (6 : ℚ) ^ (R - Φ.lag) * ((d : ℚ) * (C * Z r)) +
          (Fintype.card (Fin Φ.dim) : ℚ) * Bd r
        ≤ 6 ^ R * ((d : ℚ) * (C ^ 3 * Z r)) + 6 ^ R * ((d : ℚ) * (C ^ 3 * Z r)) :=
          add_le_add t1 t2
      _ = 2 * (6 : ℚ) ^ R * ((d : ℚ) * ((C : ℚ) ^ 3 * D)) * E r := by
          show 6 ^ R * ((d : ℚ) * (C ^ 3 * ((D : ℚ) * E r))) +
            6 ^ R * ((d : ℚ) * (C ^ 3 * ((D : ℚ) * E r))) = _
          ring
      _ ≤ _ := t4
  -- the retained heights are height-good
  have hgood : ∀ r, r + R ≤ J →
      Submodule.span ℚ (genV 𝒬 K Z (r + R)) = Submodule.span ℚ (genV 𝒬 K Z r) →
      Submodule.span ℚ (genU K Bd (r + R)) = Submodule.span ℚ (genU K Bd r) →
      Φ.toSystem.HeightGood i (r + R) q := by
    intro r hrJ hV hU m hm m' hm' hq hq' hconn
    right
    -- the total witness along a simple path
    have hθ0 : 0 ≤ Φ.curThr i := by
      rw [B.cur_eq]
      exact div_nonneg (by linarith) B.rt_pos.le
    obtain ⟨n, hn, hx⟩ := connected_witness (Φ := Φ) (M := Φ.list i) (i := i)
      (h := r + R) (D := D) (θ := Φ.curThr i) hθ0 hlist hm hconn
    obtain ⟨a, haD, haoff⟩ := B.offset_eq m hm m' hm' hq hq'
    have hslope := B.slope_eq m hm m' hm' hq hq'
    have hconst : ∀ x, Φ.omega m x - Φ.omega m' x = ev (Sum.elim B.θv Φ.theta) (joint ι (Fin Φ.dim) a) := by
      intro x
      have h1 : Φ.omega m x - Φ.omega m' x = Φ.offset m - Φ.offset m' := by
        unfold FreqData.omega
        rw [hslope]
        ring
      rw [h1]
      exact haoff
    obtain ⟨x0, hx0⟩ := B.cell_ne
    have h1 := hx x0 hx0
    rw [hconst x0, ← ev_shifted Φ B.θv a (r + R) n, B.cur_eq] at h1
    -- the gap turns this into tininess
    have hVH := hheight (r + R) hrJ a haD n hn
    have htiny : |ev (Sum.elim B.θv Φ.theta) (joint ι (Fin Φ.dim)
        (a + hor ι (Fin Φ.dim) (((6 : ℚ) ^ (r + R))⁻¹ • ic n)))| ≤ T⁻¹ / rv := by
      rcases B.gap _ hVH with h | h
      · exact h
      · exfalso
        have h2 : (D : ℝ) * (Xi / rt) < T / rt := by
          rw [← mul_div_assoc]
          exact div_lt_div_of_pos_right hT2 B.rt_pos
        exact absurd (h.trans h1) (not_le.mpr h2)
    have hWit : Wit K Z (r + R) a n := by
      refine ⟨fun k => ?_, mem_tinySpan hVH htiny⟩
      show |(n k : ℚ)| ≤ (D : ℚ) * (Φ.A0 : ℚ) ^ (r + R + 1)
      exact_mod_cast hn k
    -- the descent of Lemma 8.3
    obtain ⟨m1, hm1, hm1K⟩ := descent 𝒬 K Z Bd E (C : ℚ) d r R Φ.lag hlag.le (hZ0 r)
      (hBd0 r) (by linarith) hV hU
      (fun b hb hbS => cramerExp_of_height hD hC _ (fun v hv => hv.1) hb hbS)
      (by exact_mod_cast hCR) (hBsize r) (hEsize r) haD hWit
    -- Lemma 8.2 and the PRE threshold
    have hm1' : ∀ k, |m1 k| ≤ (Φ.A0 : ℤ) ^ (r + R - Φ.lag + 1) := by
      intro k
      have h2 : |(m1 k : ℚ)| ≤ (Φ.A0 : ℚ) ^ (r + R - Φ.lag + 1) := hm1 k
      exact_mod_cast h2
    have hVH1 := hheight (r + R - Φ.lag) (by omega) a haD m1 (by
      intro k
      refine (hm1' k).trans ?_
      have h2 : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
      exact le_mul_of_one_le_left (by positivity) h2)
    have htiny1 := tiny_of_mem (joint ι (Fin Φ.dim)) joint_injective hH1 B.rt_pos B.rt_le hT
      B.gap hVH1 hm1K
    show Φ.Adj i (r + R - Φ.lag) (Φ.preThr i) m m'
    refine ⟨m1, hm1', fun x _ => ?_⟩
    rw [hconst x, ← ev_shifted Φ B.θv a (r + R - Φ.lag) m1, B.pre_eq]
    refine htiny1.trans ?_
    have hT1 : 1 ≤ T := by linarith
    have h3 : T⁻¹ ≤ Xi := (inv_le_one_of_one_le₀ hT1).trans hXi
    exact div_le_div_of_nonneg_right h3 hrv0.le
  -- counting the remaining heights
  have hZstep : ∀ h, 6 * Z h ≤ Z (h + 1) := by
    intro h
    show 6 * ((D : ℚ) * E h) ≤ (D : ℚ) * E (h + 1)
    rw [hEadd h 1, pow_one]
    have h1 := mul_le_mul_of_nonneg_right hA6 (hZ0 h)
    calc 6 * ((D : ℚ) * E h) ≤ (Φ.A0 : ℚ) * ((D : ℚ) * E h) := h1
      _ = (D : ℚ) * ((Φ.A0 : ℚ) * E h) := by ring
  have hZmono : Monotone Z := monotone_nat_of_le_succ fun h => by
    linarith [hZstep h, hZ0 h]
  have hBmono : Monotone Bd := fun x y hxy =>
    mul_le_mul_of_nonneg_left (hZmono hxy) (by positivity)
  have hdisc := discarded_heights 𝒬 K Z Bd hBmono (fun x y hxy => spanV_mono 𝒬 K Z hZstep x y hxy)
    R (J + 1 - R)
  let W : Set ℕ := {r | r < J + 1 - R ∧
      (Submodule.span ℚ (genV 𝒬 K Z (r + R)) ≠ Submodule.span ℚ (genV 𝒬 K Z r) ∨
       Submodule.span ℚ (genU K Bd (r + R)) ≠ Submodule.span ℚ (genU K Bd r))}
  have hdisc' : (W.ncard : ℝ) ≤ (R : ℝ) * (((Fintype.card ι : ℝ) +
      Fintype.card (Fin Φ.dim)) + Fintype.card (Fin Φ.dim)) := hdisc
  have hWfin : W.Finite := (Set.finite_lt_nat (J + 1 - R)).subset fun r hr => hr.1
  have hsub : {h | h ≤ J ∧ ¬ Φ.toSystem.HeightGood i h q} ⊆
      ((range R : Finset ℕ) : Set ℕ) ∪ (fun r => r + R) '' W := by
    rintro h ⟨hhJ, hbad⟩
    rcases Nat.lt_or_ge h R with hlt | hge
    · exact Or.inl (mem_coe.mpr (mem_range.mpr hlt))
    · right
      refine ⟨h - R, ⟨by omega, ?_⟩, by
        show h - R + R = h
        omega⟩
      by_contra hno
      apply hbad
      have h1 := hgood (h - R) (by omega) (not_not.mp fun h2 => hno (Or.inl h2))
        (not_not.mp fun h2 => hno (Or.inr h2))
      have e : h - R + R = h := by omega
      rwa [e] at h1
  have hc1 := Set.ncard_le_ncard hsub ((finite_toSet _).union (hWfin.image _))
  have hc2 := hc1.trans (Set.ncard_union_le _ _)
  have hc3 : ((fun r => r + R) '' W).ncard ≤ W.ncard := Set.ncard_image_le hWfin
  rw [Set.ncard_coe_finset, card_range] at hc2
  have hc4 := hc2.trans (Nat.add_le_add_left hc3 R)
  have hc5 : (Set.ncard {h | h ≤ J ∧ ¬ Φ.toSystem.HeightGood i h q} : ℝ) ≤
      (R : ℝ) + (W.ncard : ℝ) := by exact_mod_cast hc4
  rw [Fintype.card_fin] at hdisc'
  have hfin : (R : ℝ) + (R : ℝ) * (((Fintype.card ι : ℝ) + Φ.dim) + Φ.dim) =
      (R : ℝ) * ((Fintype.card ι : ℝ) + Φ.dim + Φ.dim + 1) := by ring
  linarith

end

end OpenAI086.Manuscript.Stab

#print axioms OpenAI086.Manuscript.Stab.height_stabilization
