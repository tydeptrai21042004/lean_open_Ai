import OpenAI086.PaperProofs.PaperSparseDensityPower
import OpenAI086.Foundations.SparsePairBudget

/-! V116: real-frequency finite data for Lemma 9.1 (pp.81–82).
A tuple is encoded by four real coordinates, with the non-core coordinate
fixed to zero. This is equivalent to tuples on the designated core roles.
The main sparse-density conclusion is a goal, NOT an asserted theorem.
The initial mass estimates below have source proof candidates. -/
namespace OpenAI086

variable {gap : ℝ}

abbrev V116Role := Fin 4
abbrev V116Tuple := V116Role → ℝ

structure V116ProgressionData (d : ℕ) where
  core : Finset V116Role
  labels : V116Role → Finset ℝ
  scales : Finset ℤ
  tuples : ℤ → Finset V116Tuple
  zeta : Fin d → ℝ
  R0 : ℝ
  M : ℝ
  L : ℝ
  B : ℝ
  μ : ℝ
  ν : ℝ
  Q : ℝ
  Sig : ℝ
  sideBudget : ℤ → ℝ

noncomputable def V116ProgressionData.radius {d : ℕ} (D : V116ProgressionData d) (s : ℤ) : ℝ :=
  D.R0 * (2:ℝ)^s

def V116ProgressionData.count {d : ℕ} (D : V116ProgressionData d) (s : ℤ) : ℕ :=
  (D.tuples s).card

noncomputable def v116Shift {d : ℕ} (n : Fin d → ℤ) (ζ : Fin d → ℝ) : ℝ :=
  ∑ i, (n i:ℝ)*ζ i

def v116ShiftBound {d : ℕ} (n : Fin d → ℤ) (Q : ℝ) : Prop :=
  ∀ i, |(n i:ℝ)| ≤ Q

noncomputable def v116PairSet {d : ℕ} (D : V116ProgressionData d)
    (i j : V116Role) (s : ℤ) : Finset (ℝ × ℝ) := by
  classical
  exact (D.tuples s).image (fun a => (a i,a j))

noncomputable def v116PairOccurrences {d : ℕ} (D : V116ProgressionData d)
    (i j : V116Role) (a b : ℝ) : Finset ℤ := by
  classical
  exact D.scales.filter (fun s => (a,b) ∈ v116PairSet D i j s)

noncomputable def v116LabelIncidence {d : ℕ} (D : V116ProgressionData d)
    (i : V116Role) (a : ℝ) (s : ℤ) : ℕ := by
  classical
  exact ((D.tuples s).filter (fun t => t i = a)).card

/-- The numerical assumptions and all five hypotheses of Lemma 9.1,
with the reserve constant kept explicit. No arbitrary predicate stands
in for frequency separation or for the annular progression witnesses. -/
structure V116SparseHypotheses {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ) (gap : ℝ := 1000) : Prop where
  core_card : D.core.card = 3 ∨ D.core.card = 4
  radius_pos : 0 < D.R0
  M_ge : 1 ≤ D.M
  L_ge : 1 ≤ D.L
  B_ge : 1 ≤ D.B
  mu_pos : 0 < D.μ
  mu_le : D.μ ≤ 1
  nu_ge : 1 ≤ D.ν
  label_bound : ∀ i ∈ D.core, ((D.labels i).card:ℝ) ≤ D.M
  tuple_labels : ∀ s ∈ D.scales, ∀ a ∈ D.tuples s,
    (∀ i ∈ D.core, a i ∈ D.labels i) ∧ (∀ i ∉ D.core, a i = 0)
  pair_unique : ∀ i ∈ D.core, ∀ j ∈ D.core, i ≠ j →
    ∀ s ∈ D.scales, ∀ t ∈ D.scales,
      ∀ a ∈ D.tuples s, ∀ b ∈ D.tuples t,
        a i = b i → a j = b j → a = b
  pair_occurs : ∀ i ∈ D.core, ∀ j ∈ D.core, i ≠ j →
    ∀ a b, ((v116PairOccurrences D i j a b).card:ℝ) ≤ D.L
  side_nonneg : ∀ s ∈ D.scales, 0 ≤ D.sideBudget s
  side_sum : D.core.card = 3 → (∑ s ∈ D.scales, D.sideBudget s) ≤ D.M
  side_incidence : D.core.card = 3 → ∀ s ∈ D.scales, ∀ i ∈ D.core,
    ∀ a ∈ D.labels i, (v116LabelIncidence D i a s:ℝ) ≤ D.sideBudget s
  separated : ∀ i ∈ D.core, ∀ s ∈ D.scales, ∀ t ∈ D.scales,
    ∀ a ∈ D.tuples s, ∀ b ∈ D.tuples t, a i ≠ b i →
      ∀ n : Fin d → ℤ, v116ShiftBound n D.Q →
        D.Sig * max (D.radius s) (D.radius t) < |a i-b i+v116Shift n D.zeta|
  annular : ∀ s ∈ D.scales, ∀ a ∈ D.tuples s,
    ∀ T : Finset V116Role, T ⊆ D.core → T.card = 3 → ∀ l : V116Role, l ∉ T →
      ∃ n : Fin d → ℤ, v116ShiftBound n D.B ∧
        D.μ * D.radius s ≤ |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i) + 36*v116Shift n D.zeta| ∧
        |(∑ i ∈ T, ((i.val:ℝ)-(l.val:ℝ))*a i) + 36*v116Shift n D.zeta| ≤ D.ν * D.radius s
  pure_shift_gap : ∀ s ∈ D.scales, (D.tuples s).Nonempty →
    ∀ n : Fin d → ℤ, v116ShiftBound n D.Q →
      ¬ (D.μ * D.radius s / gap ≤ |v116Shift n D.zeta| ∧
        |v116Shift n D.zeta| ≤ gap*D.ν*D.radius s)
  shift_reserve : Cres*((d:ℝ)+1)^2*D.B ≤ D.Q
  separation_reserve : Cres*((d:ℝ)+1)^2*D.ν ≤ D.Sig

noncomputable def v116SparseLog {d : ℕ} (D : V116ProgressionData d) : ℝ :=
  1 + Real.log (2+((d:ℝ)+1)^2*D.ν/D.μ)/Real.log 2

/-- Exact quantitative conclusion targeted by the sparse-count proof.
This definition deliberately has no proof declaration claiming it holds. -/
noncomputable def V116SparseMassGoal : Prop := by
  classical
  exact ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧ ∀ (d : ℕ) (D : V116ProgressionData d),
    V116SparseHypotheses D Cres 1000 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∑ s ∈ D.scales.filter (fun s => (D.count s:ℝ) ≤ δ*D.M^2), (D.count s:ℝ)) ≤
        C*v116SparseLog D*D.L^29*δ^(1/2080:ℝ)*D.M^2

/-- Actual tuple cardinal equals the pair image cardinal, from the
pair-determination hypothesis (not a supplied numerical bound). -/
theorem v116_pair_card {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (i j : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (s : ℤ) (hs : s ∈ D.scales) :
    (v116PairSet D i j s).card = D.count s := by
  classical
  unfold v116PairSet V116ProgressionData.count
  apply Finset.card_image_iff.mpr
  intro a ha b hb hab
  exact H.pair_unique i hi j hj hij s hs s hs a ha b hb
    (congrArg Prod.fst hab) (congrArg Prod.snd hab)

theorem v116_pair_subset {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (i j : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (s : ℤ) (hs : s ∈ D.scales) :
    v116PairSet D i j s ⊆ (D.labels i).product (D.labels j) := by
  classical
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (show x ∈ (D.tuples s).image (fun a => (a i,a j)) from hx)
  exact Finset.mem_product.mpr ⟨(H.tuple_labels s hs a ha).1 i hi,
    (H.tuple_labels s hs a ha).1 j hj⟩

/-- Pair determination yields the single-scale bound N_s ≤ M². -/
theorem v116_actual_scale_count {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (i j : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (s : ℤ) (hs : s ∈ D.scales) : (D.count s:ℝ) ≤ D.M^2 := by
  have hc := Finset.card_le_card (v116_pair_subset D Cres H i j hi hj s hs)
  rw [v116_pair_card D Cres H i j hi hj hij s hs, Finset.card_product] at hc
  have hc' : (D.count s:ℝ) ≤ ((D.labels i).card:ℝ)*((D.labels j).card:ℝ) := by exact_mod_cast hc
  calc
    _ ≤ _ := hc'
    _ ≤ D.M*D.M := mul_le_mul (H.label_bound i hi) (H.label_bound j hj) (by positivity) (by linarith [H.M_ge])
    _ = _ := by ring

/-- Count all actual tuple occurrences via pair images. This proves the
initial L M² mass estimate in the proof of Lemma 9.1, not its density saving. -/
theorem v116_actual_total_mass {d : ℕ} (D : V116ProgressionData d) (Cres : ℝ)
    (H : V116SparseHypotheses D Cres gap) (i j : V116Role)
    (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j) :
    (∑ s ∈ D.scales, (D.count s:ℝ)) ≤ D.L*D.M^2 := by
  classical
  let P := (D.labels i).product (D.labels j)
  have he (s : ℤ) (hs : s ∈ D.scales) : (D.count s:ℝ) =
      ∑ x ∈ P, if x ∈ v116PairSet D i j s then (1:ℝ) else 0 := by
    rw [← v116_pair_card D Cres H i j hi hj hij s hs, ← Finset.sum_filter]
    have hfilter : P.filter (fun x => x ∈ v116PairSet D i j s) = v116PairSet D i j s := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨v116_pair_subset D Cres H i j hi hj s hs h,h⟩⟩
    rw [hfilter]
    simp
  calc
    _ = ∑ s ∈ D.scales, ∑ x ∈ P, if x ∈ v116PairSet D i j s then (1:ℝ) else 0 :=
      Finset.sum_congr rfl he
    _ = ∑ x ∈ P, ∑ s ∈ D.scales, if x ∈ v116PairSet D i j s then (1:ℝ) else 0 := by rw [Finset.sum_comm]
    _ ≤ ∑ _x ∈ P, D.L := by
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_filter]
      rcases x with ⟨a,b⟩
      simpa [v116PairOccurrences] using H.pair_occurs i hi j hj hij a b
    _ = ((P.card:ℝ))*D.L := by simp [nsmul_eq_mul]
    _ ≤ D.M^2*D.L := by
      apply mul_le_mul_of_nonneg_right _ (by linarith [H.L_ge])
      dsimp [P]
      rw [Finset.card_product, Nat.cast_mul]
      simpa [pow_two] using mul_le_mul (H.label_bound i hi) (H.label_bound j hj)
        (by positivity : 0 ≤ ((D.labels j).card:ℝ)) (by linarith [H.M_ge] : 0 ≤ D.M)
    _ = _ := by ring

/-- Proposition 9.2's powered-count conversion for the actual tuple data.
The density bound is explicitly an input from the still-open Lemma 9.1. -/
theorem v116_actual_powered_count {d : ℕ} (D : V116ProgressionData d)
    (Cres C p : ℝ) (H : V116SparseHypotheses D Cres gap)
    (hC : 0 ≤ C) (hp : 0 < p) (hp1 : p < 1) (hgap : 1-p < (1/2080:ℝ))
    (i j : V116Role) (hi : i ∈ D.core) (hj : j ∈ D.core) (hij : i ≠ j)
    (hmass : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∑ s ∈ D.scales.filter (fun s => (D.count s:ℝ) ≤ δ*D.M^2), (D.count s:ℝ)) ≤
        C*v116SparseLog D*D.L^29*δ^(1/2080:ℝ)*D.M^2) :
    (∑ s ∈ D.scales, (D.count s:ℝ)^p) ≤
      (D.M^2)^p * ((C*v116SparseLog D*D.L^29)/
        ((1/2:ℝ)^(1-p)*(1-(1/2:ℝ)^(1/2080:ℝ)/(1/2:ℝ)^(1-p)))) := by
  have hM : 0 < D.M := by linarith [H.M_ge]
  have hL : 0 ≤ D.L := by linarith [H.L_ge]
  have hlog : 0 ≤ v116SparseLog D := by
    unfold v116SparseLog
    have hnu : 0 ≤ D.ν := by linarith [H.nu_ge]
    have harg : 1 ≤ 2+((d:ℝ)+1)^2*D.ν/D.μ := by
      have hq := div_nonneg (mul_nonneg (sq_nonneg ((d:ℝ)+1)) hnu) H.mu_pos.le
      linarith
    have hl := Real.log_nonneg harg
    have h2 : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
    linarith [div_nonneg hl h2]
  exact v40_scale_density_power D.scales (fun s => (D.count s:ℝ)) D.M p
    (1/2080) (C*v116SparseLog D*D.L^29) hM hp hp1 hgap
    (mul_nonneg (mul_nonneg hC hlog) (pow_nonneg hL 29))
    (fun s hs => ⟨by positivity, v116_actual_scale_count D Cres H i j hi hj hij s hs⟩)
    hmass

end OpenAI086
