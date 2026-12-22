import OpenAI086.Manuscript.Lemma85_86

/-!
# Lemma 8.3 of the manuscript (pp. 68-69): the lattice descent

Let `K` be the rational tiny-frequency space of a nonexceptional primary, in the
coordinates `(θ_v, ϑ)`, and `KB = {w : (0,w) ∈ K}`.  This file proves

* `descent`: at a height `h = r + R` at which neither of the two spaces `V`, `U`
  of the manuscript changes between `r` and `h`, a relation
  `a + (0, m / 6^h) ∈ K` with `|m| ≤ D E_h` can be replaced by
  `a + (0, m' / 6^(h-Δ)) ∈ K` with `|m'| ≤ E_(h-Δ)`;
* `discarded_heights`: at most `R (dim (θ_v,ϑ) + dim ϑ)` heights are lost.

Two inputs are kept visible.  `CramerExp` is the output of Cramer's rule in the
choice of `C_*` (p. 66): a bounded-height vector of the span is a combination of
generators with coefficients and common denominator at most `C`.  The hypotheses
`hB`, `hE` are the two "permitted fixed-power choices of `A₀`".  Passing from
`K`-membership to the edge inequality (22) is Lemma 8.2 and is not part of this file.
-/

namespace OpenAI086.Manuscript.Stab

open Finset
open scoped Classical

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The inclusion `w ↦ (0, w)`. -/
abbrev hor (ι κ : Type*) : (κ → ℚ) →ₗ[ℚ] ((ι → ℚ) × (κ → ℚ)) :=
  LinearMap.inr ℚ (ι → ℚ) (κ → ℚ)

/-- An integer vector viewed as a rational one. -/
def ic (m : κ → ℤ) : κ → ℚ := fun k => (m k : ℚ)

theorem ic_apply (m : κ → ℤ) (k : κ) : ic m k = (m k : ℚ) := rfl

/-- `KB = {w : (0,w) ∈ K}`. -/
def KB (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ))) : Submodule ℚ (κ → ℚ) := K.comap (hor ι κ)

theorem mem_KB {K : Submodule ℚ ((ι → ℚ) × (κ → ℚ))} {w : κ → ℚ} :
    w ∈ KB K ↔ hor ι κ w ∈ K := Iff.rfl

/-- `m` is a witness for `q` at height `i`: `|m| ≤ D E_i` and `q + (0, m/6^i) ∈ K`. -/
def Wit (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ))) (Z : ℕ → ℚ) (i : ℕ)
    (q : (ι → ℚ) × (κ → ℚ)) (m : κ → ℤ) : Prop :=
  (∀ k, |(m k : ℚ)| ≤ Z i) ∧ q + hor ι κ (((6 : ℚ) ^ i)⁻¹ • ic m) ∈ K

/-- Generators of `V_i`: vectors of the bounded-height family `𝒬` with a witness. -/
def genV (𝒬 : Set ((ι → ℚ) × (κ → ℚ))) (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ)))
    (Z : ℕ → ℚ) (i : ℕ) : Set ((ι → ℚ) × (κ → ℚ)) :=
  {q | q ∈ 𝒬 ∧ ∃ m, Wit K Z i q m}

/-- Generators of `U_i`: integer vectors of `KB` of size at most `B_i`. -/
def genU (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ))) (B : ℕ → ℚ) (i : ℕ) : Set (κ → ℚ) :=
  {w | w ∈ KB K ∧ ∃ n : κ → ℤ, w = ic n ∧ ∀ k, |(n k : ℚ)| ≤ B i}

/-- The output of Cramer's rule: `a` is a combination of at most `d` members of `S`
whose coefficients are at most `C` and have a common denominator at most `C`. -/
def CramerExp (S : Set ((ι → ℚ) × (κ → ℚ))) (a : (ι → ℚ) × (κ → ℚ)) (d : ℕ) (C : ℚ) : Prop :=
  ∃ (n : ℕ) (v : Fin n → (ι → ℚ) × (κ → ℚ)) (b : Fin n → ℚ) (q : ℕ) (c : Fin n → ℤ),
    n ≤ d ∧ (∀ j, v j ∈ S) ∧ (∑ j, b j • v j) = a ∧ 0 < q ∧ (q : ℚ) ≤ C ∧
      (∀ j, (q : ℚ) * b j = (c j : ℚ)) ∧ ∀ j, |b j| ≤ C

/-! ### Arithmetic of the denominator -/

/-- A number below `2^k` is a divisor of `6^k` times a number prime to six. -/
theorem coprime_split (k : ℕ) : ∀ q : ℕ, 0 < q → q < 2 ^ k →
    ∃ g q' g' : ℕ, q = g * q' ∧ 6 ^ k = g * g' ∧ Nat.Coprime q' 6 := by
  induction k with
  | zero =>
    intro q h0 h1
    rw [pow_zero] at h1
    omega
  | succ k ih =>
    intro q h0 h1
    rw [pow_succ] at h1
    by_cases h2 : 2 ∣ q
    · obtain ⟨q1, rfl⟩ := h2
      obtain ⟨g, q', g', e1, e2, e3⟩ := ih q1 (by omega) (by omega)
      refine ⟨2 * g, q', 3 * g', ?_, ?_, e3⟩
      · rw [e1]
        ring
      · rw [pow_succ, e2]
        ring
    · by_cases h3 : 3 ∣ q
      · obtain ⟨q1, rfl⟩ := h3
        obtain ⟨g, q', g', e1, e2, e3⟩ := ih q1 (by omega) (by omega)
        refine ⟨3 * g, q', 2 * g', ?_, ?_, e3⟩
        · rw [e1]
          ring
        · rw [pow_succ, e2]
          ring
      · refine ⟨1, q, 6 ^ (k + 1), by ring, by ring, ?_⟩
        have c2 : Nat.Coprime q 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
        have c3 : Nat.Coprime q 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
        have h := Nat.Coprime.mul_right c2 c3
        exact h

/-- `U ∩ ℤ^κ` is saturated. -/
theorem saturated (U : Submodule ℚ (κ → ℚ)) (n : ℤ) (hn : n ≠ 0) (w : κ → ℤ)
    (h : ic (fun k => n * w k) ∈ U) : ic w ∈ U := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have e : ic w = (n : ℚ)⁻¹ • ic (fun k => n * w k) := by
    funext k
    show (w k : ℚ) = (n : ℚ)⁻¹ * ((n * w k : ℤ) : ℚ)
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  rw [e]
  exact U.smul_mem _ h

/-! ### Rounding along a small spanning set -/

/-- If an integer vector `x` differs from a rational target `t` by an element of the
span of integer vectors of size at most `B`, some integer vector `y ≡ x` modulo that
span is within `dim · B` of `t`.  No lattice basis, and hence no covolume, is used. -/
theorem small_rep (S : Set (κ → ℚ)) (B : ℚ) (hB : 0 ≤ B)
    (hS : ∀ w ∈ S, ∃ n : κ → ℤ, w = ic n ∧ ∀ k, |(n k : ℚ)| ≤ B)
    (x : κ → ℤ) (t : κ → ℚ) (h : ic x - t ∈ Submodule.span ℚ S) :
    ∃ y : κ → ℤ, ic x - ic y ∈ Submodule.span ℚ S ∧
      ∀ k, |(y k : ℚ) - t k| ≤ (Fintype.card κ : ℚ) * B := by
  classical
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℚ S
  have hfin : b.Finite := hli.setFinite
  lift b to Finset (κ → ℚ) using hfin
  have hcard : b.card ≤ Fintype.card κ := by
    have h1 := LinearIndependent.finset_card_le_finrank hli
    rwa [Module.finrank_fintype_fun_eq_card] at h1
  rw [← hspan] at h
  obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp h
  have hn : ∀ w ∈ b, ∃ n : κ → ℤ, w = ic n ∧ ∀ k, |(n k : ℚ)| ≤ B :=
    fun w hw => hS w (hbS (Finset.mem_coe.mpr hw))
  choose! n hn1 hn2 using hn
  refine ⟨fun k => x k - ∑ w ∈ b, ⌊f w⌋ * n w k, ?_, ?_⟩
  · have e : ic x - ic (fun k => x k - ∑ w ∈ b, ⌊f w⌋ * n w k) =
        ∑ w ∈ b, ((⌊f w⌋ : ℤ) : ℚ) • w := by
      funext k
      rw [Pi.sub_apply, Finset.sum_apply, ic_apply, ic_apply]
      push_cast
      rw [sub_sub_cancel]
      refine sum_congr rfl fun w hw => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      congr 1
      exact (congrFun (hn1 w hw) k).symm
    rw [e]
    exact Submodule.sum_mem _ fun w hw =>
      Submodule.smul_mem _ _ (Submodule.subset_span (hbS (Finset.mem_coe.mpr hw)))
  · intro k
    have hk : (x k : ℚ) - t k = ∑ w ∈ b, f w * (n w k : ℚ) := by
      have h1 := congrFun hf k
      rw [Finset.sum_apply, Pi.sub_apply, ic_apply] at h1
      rw [← h1]
      refine sum_congr rfl fun w hw => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      congr 1
      exact congrFun (hn1 w hw) k
    have e : ((x k - ∑ w ∈ b, ⌊f w⌋ * n w k : ℤ) : ℚ) - t k =
        ∑ w ∈ b, (f w - ((⌊f w⌋ : ℤ) : ℚ)) * (n w k : ℚ) := by
      have h2 : ∑ w ∈ b, (f w - ((⌊f w⌋ : ℤ) : ℚ)) * (n w k : ℚ) =
          ∑ w ∈ b, f w * (n w k : ℚ) - ∑ w ∈ b, ((⌊f w⌋ : ℤ) : ℚ) * (n w k : ℚ) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun w _ => by ring
      rw [h2, ← hk]
      push_cast
      ring
    show |((x k - ∑ w ∈ b, ⌊f w⌋ * n w k : ℤ) : ℚ) - t k| ≤ _
    rw [e]
    calc |∑ w ∈ b, (f w - ((⌊f w⌋ : ℤ) : ℚ)) * (n w k : ℚ)|
        ≤ ∑ w ∈ b, |(f w - ((⌊f w⌋ : ℤ) : ℚ)) * (n w k : ℚ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ b, B := by
          refine sum_le_sum fun w hw => ?_
          rw [abs_mul]
          have h1 : |f w - ((⌊f w⌋ : ℤ) : ℚ)| ≤ 1 := by
            have a1 := Int.floor_le (f w)
            have a2 := Int.lt_floor_add_one (f w)
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          calc |f w - ((⌊f w⌋ : ℤ) : ℚ)| * |(n w k : ℚ)| ≤ 1 * B :=
                mul_le_mul h1 (hn2 w hw k) (abs_nonneg _) zero_le_one
            _ = B := one_mul B
      _ = (b.card : ℚ) * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card κ : ℚ) * B :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

/-! ### The descent -/

/-- **Lemma 8.3, descent at a retained height.** -/
theorem descent (𝒬 : Set ((ι → ℚ) × (κ → ℚ))) (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ)))
    (Z B E : ℕ → ℚ) (C : ℚ) (d r R lag : ℕ) (hlag : lag ≤ R)
    (hZ : 0 ≤ Z r) (hB0 : 0 ≤ B r) (hC : 0 ≤ C)
    -- neither space changes between the heights `r` and `r + R`
    (hV : Submodule.span ℚ (genV 𝒬 K Z (r + R)) = Submodule.span ℚ (genV 𝒬 K Z r))
    (hU : Submodule.span ℚ (genU K B (r + R)) = Submodule.span ℚ (genU K B r))
    -- Cramer's rule for bounded-height vectors in the span at height `r`
    (hCr : ∀ a ∈ 𝒬, a ∈ Submodule.span ℚ (genV 𝒬 K Z r) → CramerExp (genV 𝒬 K Z r) a d C)
    -- parameter choices: `R' > log₂ C_* + Δ`, and the choice of `A₀`
    (hC2 : C < 2 ^ (R - lag))
    (hBsize : C * Z (r + R) + 6 ^ R * ((d : ℚ) * (C * C * Z r)) ≤ B (r + R))
    (hEsize : 6 ^ (R - lag) * ((d : ℚ) * (C * Z r)) + (Fintype.card κ : ℚ) * B r ≤
      E (r + R - lag))
    {a : (ι → ℚ) × (κ → ℚ)} (ha : a ∈ 𝒬) {m : κ → ℤ} (hm : Wit K Z (r + R) a m) :
    ∃ m' : κ → ℤ, (∀ k, |(m' k : ℚ)| ≤ E (r + R - lag)) ∧
      a + hor ι κ (((6 : ℚ) ^ (r + R - lag))⁻¹ • ic m') ∈ K := by
  classical
  have h6 : (6 : ℚ) ≠ 0 := by norm_num
  have haV : a ∈ Submodule.span ℚ (genV 𝒬 K Z r) := by
    rw [← hV]
    exact Submodule.subset_span ⟨ha, m, hm⟩
  obtain ⟨n, v, b, q, c, hnd, hv, hsum, hq0, hqC, hc, hbC⟩ := hCr a ha haV
  have hw : ∀ j, ∃ m, Wit K Z r (v j) m := fun j => (hv j).2
  choose mj hmj using hw
  have hnd' : (n : ℚ) ≤ d := by exact_mod_cast hnd
  -- the target vector
  set T : κ → ℚ := fun k => ∑ j, b j * (mj j k : ℚ) with hT
  have hTbound : ∀ k, |T k| ≤ (d : ℚ) * (C * Z r) := by
    intro k
    calc |T k| ≤ ∑ j, |b j * (mj j k : ℚ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, C * Z r := sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hbC j) ((hmj j).1 k) (abs_nonneg _) hC
      _ = (n : ℚ) * (C * Z r) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hnd' (mul_nonneg hC hZ)
  -- Step 1: subtract the relations of the generators
  have s1 : ((6 : ℚ) ^ (r + R))⁻¹ • ic m - ((6 : ℚ) ^ r)⁻¹ • T ∈ KB K := by
    rw [mem_KB]
    have h1 : ∑ j, b j • (v j + hor ι κ (((6 : ℚ) ^ r)⁻¹ • ic (mj j))) ∈ K :=
      K.sum_mem fun j _ => K.smul_mem _ (hmj j).2
    have h2 : ∑ j, b j • (v j + hor ι κ (((6 : ℚ) ^ r)⁻¹ • ic (mj j))) =
        a + hor ι κ (((6 : ℚ) ^ r)⁻¹ • T) := by
      have h3 : ∀ j, b j • (v j + hor ι κ (((6 : ℚ) ^ r)⁻¹ • ic (mj j))) =
          b j • v j + hor ι κ (b j • (((6 : ℚ) ^ r)⁻¹ • ic (mj j))) := by
        intro j
        rw [smul_add, map_smul (hor ι κ) (b j)]
      have h4 : ∑ j, b j • (((6 : ℚ) ^ r)⁻¹ • ic (mj j)) = ((6 : ℚ) ^ r)⁻¹ • T := by
        funext k
        rw [Finset.sum_apply]
        show ∑ j, b j * (((6 : ℚ) ^ r)⁻¹ * (mj j k : ℚ)) = ((6 : ℚ) ^ r)⁻¹ * T k
        show _ = ((6 : ℚ) ^ r)⁻¹ * ∑ j, b j * (mj j k : ℚ)
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [sum_congr rfl fun j _ => h3 j, sum_add_distrib, hsum, ← map_sum (hor ι κ), h4]
    rw [h2] at h1
    have h5 := K.sub_mem hm.2 h1
    have h6' : a + hor ι κ (((6 : ℚ) ^ (r + R))⁻¹ • ic m) -
        (a + hor ι κ (((6 : ℚ) ^ r)⁻¹ • T)) =
        hor ι κ (((6 : ℚ) ^ (r + R))⁻¹ • ic m - ((6 : ℚ) ^ r)⁻¹ • T) := by
      rw [map_sub]
      abel
    rwa [h6'] at h5
  have s1' : ic m - (6 : ℚ) ^ R • T ∈ KB K := by
    have h1 := (KB K).smul_mem ((6 : ℚ) ^ (r + R)) s1
    have h2 : (6 : ℚ) ^ (r + R) • (((6 : ℚ) ^ (r + R))⁻¹ • ic m - ((6 : ℚ) ^ r)⁻¹ • T) =
        ic m - (6 : ℚ) ^ R • T := by
      funext k
      show (6 : ℚ) ^ (r + R) * (((6 : ℚ) ^ (r + R))⁻¹ * (m k : ℚ) - ((6 : ℚ) ^ r)⁻¹ * T k) =
        (m k : ℚ) - (6 : ℚ) ^ R * T k
      have p1 : (6 : ℚ) ^ r ≠ 0 := pow_ne_zero _ h6
      have p2 : (6 : ℚ) ^ (r + R) ≠ 0 := pow_ne_zero _ h6
      have p3 : (6 : ℚ) ^ (r + R) * ((6 : ℚ) ^ r)⁻¹ = (6 : ℚ) ^ R := by
        rw [pow_add, mul_comm ((6 : ℚ) ^ r), mul_assoc, mul_inv_cancel₀ p1, mul_one]
      rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ p2, one_mul, p3]
    rwa [h2] at h1
  -- Step 2: clear the common denominator
  set N : κ → ℤ := fun k => ∑ j, c j * mj j k with hN
  have hqT : ∀ k, (q : ℚ) * T k = (N k : ℚ) := by
    intro k
    show (q : ℚ) * ∑ j, b j * (mj j k : ℚ) = ((∑ j, c j * mj j k : ℤ) : ℚ)
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [← mul_assoc, hc j]
  set W : κ → ℤ := fun k => (q : ℤ) * m k - 6 ^ R * N k with hW
  have hWe : ic W = (q : ℚ) • (ic m - (6 : ℚ) ^ R • T) := by
    funext k
    show ((((q : ℤ) * m k - 6 ^ R * N k : ℤ)) : ℚ) =
      (q : ℚ) * ((m k : ℚ) - (6 : ℚ) ^ R * T k)
    push_cast
    rw [← hqT k]
    ring
  have hWK : ic W ∈ KB K := by
    rw [hWe]
    exact (KB K).smul_mem _ s1'
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hWsize : ∀ k, |(W k : ℚ)| ≤ B (r + R) := by
    intro k
    have e : (W k : ℚ) = (q : ℚ) * (m k : ℚ) - 6 ^ R * (N k : ℚ) := by
      show (((q : ℤ) * m k - 6 ^ R * N k : ℤ) : ℚ) = _
      first
        | (push_cast; ring)
        | push_cast
    have t1 : |(q : ℚ) * (m k : ℚ)| ≤ C * Z (r + R) := by
      rw [abs_mul, abs_of_pos hq0']
      exact mul_le_mul hqC (hm.1 k) (abs_nonneg _) hC
    have t2 : |(N k : ℚ)| ≤ (d : ℚ) * (C * C * Z r) := by
      rw [← hqT k, abs_mul, abs_of_pos hq0']
      calc (q : ℚ) * |T k| ≤ C * ((d : ℚ) * (C * Z r)) :=
            mul_le_mul hqC (hTbound k) (abs_nonneg _) hC
        _ = _ := by ring
    have h6R : (0 : ℚ) < 6 ^ R := by positivity
    have t3 : |6 ^ R * (N k : ℚ)| ≤ 6 ^ R * ((d : ℚ) * (C * C * Z r)) := by
      rw [abs_mul, abs_of_pos h6R]
      exact mul_le_mul_of_nonneg_left t2 h6R.le
    rw [e]
    have t4 : |(q : ℚ) * (m k : ℚ) - 6 ^ R * (N k : ℚ)| ≤
        |(q : ℚ) * (m k : ℚ)| + |6 ^ R * (N k : ℚ)| := by
      have h := abs_add_le ((q : ℚ) * (m k : ℚ)) (-(6 ^ R * (N k : ℚ)))
      rwa [abs_neg, ← sub_eq_add_neg] at h
    linarith
  -- both spaces `U` coincide, so `W` belongs to the one at height `r`
  set U : Submodule ℚ (κ → ℚ) := Submodule.span ℚ (genU K B r) with hUdef
  have hUK : U ≤ KB K := by
    rw [hUdef]
    exact Submodule.span_le.mpr fun w hw => hw.1
  have hWU : ic W ∈ U := by
    have h1 : ic W ∈ Submodule.span ℚ (genU K B (r + R)) :=
      Submodule.subset_span ⟨hWK, W, rfl, hWsize⟩
    rw [hU] at h1
    exact h1
  -- Step 3: divide by `6^Δ` in the torsion-free quotient
  have hqlt : q < 2 ^ (R - lag) := by exact_mod_cast hqC.trans_lt hC2
  obtain ⟨g, q', g', e1, e2, e3⟩ := coprime_split (R - lag) q hq0 hqlt
  have hg : (g : ℤ) ≠ 0 := by
    intro h0
    have h1 : g = 0 := by exact_mod_cast h0
    rw [h1, zero_mul] at e1
    omega
  have hpow : (6 : ℤ) ^ R = 6 ^ lag * ((g : ℤ) * g') := by
    have h1 : (6 : ℤ) ^ (R - lag) = (g : ℤ) * g' := by exact_mod_cast e2
    rw [← h1, ← pow_add, Nat.add_sub_cancel' hlag]
  have s3 : ic (fun k => (q' : ℤ) * m k - 6 ^ lag * (g' * N k)) ∈ U := by
    refine saturated U g hg _ ?_
    have h1 : (fun k => (g : ℤ) * ((q' : ℤ) * m k - 6 ^ lag * (g' * N k))) = W := by
      funext k
      show (g : ℤ) * ((q' : ℤ) * m k - 6 ^ lag * (g' * N k)) = (q : ℤ) * m k - 6 ^ R * N k
      rw [hpow, e1]
      push_cast
      ring
    rw [h1]
    exact hWU
  have hcop : IsCoprime (q' : ℤ) ((6 : ℤ) ^ lag) := by
    have h1 : IsCoprime (q' : ℤ) (6 : ℤ) := by
      have h2 := Nat.isCoprime_iff_coprime.mpr e3
      exact_mod_cast h2
    exact h1.pow_right
  obtain ⟨u, w, huw⟩ := hcop
  set M : κ → ℤ := fun k => u * (g' * N k) + w * m k with hM
  have s4 : ic (fun k => m k - 6 ^ lag * M k) ∈ U := by
    have h1 : ic (fun k => m k - 6 ^ lag * M k) =
        (u : ℚ) • ic (fun k => (q' : ℤ) * m k - 6 ^ lag * (g' * N k)) := by
      funext k
      show ((m k - 6 ^ lag * M k : ℤ) : ℚ) =
        (u : ℚ) * (((q' : ℤ) * m k - 6 ^ lag * (g' * N k) : ℤ) : ℚ)
      rw [← Int.cast_mul]
      congr 1
      show m k - 6 ^ lag * (u * (g' * N k) + w * m k) =
        u * ((q' : ℤ) * m k - 6 ^ lag * (g' * N k))
      linear_combination -(m k) * huw
    rw [h1]
    exact U.smul_mem _ s3
  have hq0'' : (q : ℚ) ≠ 0 := hq0'.ne'
  have s5 : ic m - (6 : ℚ) ^ R • T ∈ U := by
    have h1 : ic m - (6 : ℚ) ^ R • T = (q : ℚ)⁻¹ • ic W := by
      rw [hWe, smul_smul, inv_mul_cancel₀ hq0'', one_smul]
    rw [h1]
    exact U.smul_mem _ hWU
  have hL : (6 : ℚ) ^ lag ≠ 0 := pow_ne_zero _ h6
  have hR6 : (6 : ℚ) ^ R = 6 ^ lag * 6 ^ (R - lag) := by
    rw [← pow_add, Nat.add_sub_cancel' hlag]
  have s6 : ic M - (6 : ℚ) ^ (R - lag) • T ∈ U := by
    have h1 : ic M - (6 : ℚ) ^ (R - lag) • T =
        ((6 : ℚ) ^ lag)⁻¹ • ((ic m - (6 : ℚ) ^ R • T) - ic (fun k => m k - 6 ^ lag * M k)) := by
      funext k
      show (M k : ℚ) - (6 : ℚ) ^ (R - lag) * T k = ((6 : ℚ) ^ lag)⁻¹ *
        (((m k : ℚ) - (6 : ℚ) ^ R * T k) - ((m k - 6 ^ lag * M k : ℤ) : ℚ))
      have h2 : ((m k : ℚ) - (6 : ℚ) ^ R * T k) - ((m k - 6 ^ lag * M k : ℤ) : ℚ) =
          6 ^ lag * ((M k : ℚ) - (6 : ℚ) ^ (R - lag) * T k) := by
        rw [hR6]
        push_cast
        ring
      rw [h2, ← mul_assoc, inv_mul_cancel₀ hL, one_mul]
    rw [h1]
    exact U.smul_mem _ (U.sub_mem s5 s4)
  -- Step 4: a small integer representative
  obtain ⟨y, hy1, hy2⟩ := small_rep (genU K B r) (B r) hB0 (fun w hw => hw.2) M
    ((6 : ℚ) ^ (R - lag) • T) s6
  refine ⟨y, ?_, ?_⟩
  · intro k
    have h1 : |(y k : ℚ) - (6 : ℚ) ^ (R - lag) * T k| ≤ (Fintype.card κ : ℚ) * B r := hy2 k
    have hp : (0 : ℚ) < 6 ^ (R - lag) := by positivity
    have h2 : |(6 : ℚ) ^ (R - lag) * T k| ≤ 6 ^ (R - lag) * ((d : ℚ) * (C * Z r)) := by
      rw [abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left (hTbound k) hp.le
    have h3 := abs_add_le ((y k : ℚ) - (6 : ℚ) ^ (R - lag) * T k) ((6 : ℚ) ^ (R - lag) * T k)
    rw [sub_add_cancel] at h3
    linarith
  · -- Step 5: return to `K`
    have h1 : ic m - (6 : ℚ) ^ lag • ic y ∈ KB K := by
      have h2 : ic m - (6 : ℚ) ^ lag • ic y =
          ic (fun k => m k - 6 ^ lag * M k) + (6 : ℚ) ^ lag • (ic M - ic y) := by
        funext k
        show (m k : ℚ) - (6 : ℚ) ^ lag * (y k : ℚ) =
          ((m k - 6 ^ lag * M k : ℤ) : ℚ) + (6 : ℚ) ^ lag * ((M k : ℚ) - (y k : ℚ))
        push_cast
        ring
      rw [h2]
      exact (KB K).add_mem (hUK s4) ((KB K).smul_mem _ (hUK hy1))
    have h3 := (KB K).smul_mem ((6 : ℚ) ^ (r + R))⁻¹ h1
    rw [mem_KB] at h3
    have h4 := K.sub_mem hm.2 h3
    have h5 : ((6 : ℚ) ^ (r + R))⁻¹ • ic m -
        ((6 : ℚ) ^ (r + R))⁻¹ • (ic m - (6 : ℚ) ^ lag • ic y) =
        ((6 : ℚ) ^ (r + R - lag))⁻¹ • ic y := by
      funext k
      show ((6 : ℚ) ^ (r + R))⁻¹ * (m k : ℚ) -
        ((6 : ℚ) ^ (r + R))⁻¹ * ((m k : ℚ) - (6 : ℚ) ^ lag * (y k : ℚ)) =
        ((6 : ℚ) ^ (r + R - lag))⁻¹ * (y k : ℚ)
      have p1 : (6 : ℚ) ^ (r + R) = 6 ^ (r + R - lag) * 6 ^ lag := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have p2 : ((6 : ℚ) ^ (r + R))⁻¹ * (6 : ℚ) ^ lag = ((6 : ℚ) ^ (r + R - lag))⁻¹ := by
        rw [p1, mul_inv, mul_assoc, inv_mul_cancel₀ hL, mul_one]
      rw [← p2]
      ring
    have h6' : a + hor ι κ (((6 : ℚ) ^ (r + R))⁻¹ • ic m) -
        hor ι κ (((6 : ℚ) ^ (r + R))⁻¹ • (ic m - (6 : ℚ) ^ lag • ic y)) =
        a + hor ι κ (((6 : ℚ) ^ (r + R - lag))⁻¹ • ic y) := by
      rw [add_sub_assoc, ← map_sub, h5]
    rwa [h6'] at h4

/-! ### The number of discarded heights -/

/-- An increasing chain of subspaces changes over a window of length `R` at no more
than `R · dim` starting heights. -/
theorem chain_changes {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (X : ℕ → Submodule ℚ V) (hX : Monotone X) (R H : ℕ) :
    (((range H).filter fun r => X (r + R) ≠ X r).card : ℝ) ≤
      (R : ℝ) * (Module.finrank ℚ V : ℝ) := by
  classical
  have h1 : (((range H).filter fun r => X (r + R) ≠ X r).card : ℝ) ≤
      ∑ r ∈ range H, ((Module.finrank ℚ (X (r + R)) : ℝ) - (Module.finrank ℚ (X r) : ℝ)) := by
    rw [card_filter]
    push_cast
    refine sum_le_sum fun r _ => ?_
    have hle : X r ≤ X (r + R) := hX (Nat.le_add_right r R)
    have hf : Module.finrank ℚ (X r) ≤ Module.finrank ℚ (X (r + R)) := Submodule.finrank_mono hle
    by_cases h : X (r + R) ≠ X r
    · rw [if_pos h]
      have hlt : Module.finrank ℚ (X r) + 1 ≤ Module.finrank ℚ (X (r + R)) := by
        by_contra hcon
        have he : Module.finrank ℚ (X r) = Module.finrank ℚ (X (r + R)) := by omega
        exact h (Submodule.eq_of_le_of_finrank_eq hle he).symm
      have hlt' : (Module.finrank ℚ (X r) : ℝ) + 1 ≤ (Module.finrank ℚ (X (r + R)) : ℝ) := by
        exact_mod_cast hlt
      linarith
    · rw [if_neg h]
      have hf' : (Module.finrank ℚ (X r) : ℝ) ≤ (Module.finrank ℚ (X (r + R)) : ℝ) := by
        exact_mod_cast hf
      linarith
  refine h1.trans (lag_telescope (fun r => (Module.finrank ℚ (X r) : ℝ)) R H _
    (fun _ _ => Nat.cast_nonneg _) fun h _ => ?_)
  exact_mod_cast Submodule.finrank_le (X (H + h))

/-- **Lemma 8.3, exceptional heights.**  Apart from the first `R` heights, at most
`R (dim(θ_v,ϑ) + dim ϑ)` heights fail the hypotheses of `descent`. -/
theorem discarded_heights (𝒬 : Set ((ι → ℚ) × (κ → ℚ)))
    (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ))) (Z B : ℕ → ℚ) (hB : Monotone B)
    (hVmono : ∀ i j, i ≤ j →
      Submodule.span ℚ (genV 𝒬 K Z i) ≤ Submodule.span ℚ (genV 𝒬 K Z j)) (R H : ℕ) :
    (Set.ncard {r | r < H ∧
      (Submodule.span ℚ (genV 𝒬 K Z (r + R)) ≠ Submodule.span ℚ (genV 𝒬 K Z r) ∨
       Submodule.span ℚ (genU K B (r + R)) ≠ Submodule.span ℚ (genU K B r))} : ℝ) ≤
      (R : ℝ) * (((Fintype.card ι : ℝ) + Fintype.card κ) + Fintype.card κ) := by
  classical
  have hUmono : Monotone fun i => Submodule.span ℚ (genU K B i) := by
    intro i j hij
    refine Submodule.span_mono ?_
    rintro w ⟨hw, n, hn, hs⟩
    exact ⟨hw, n, hn, fun k => (hs k).trans (hB hij)⟩
  have c1 := chain_changes (fun i => Submodule.span ℚ (genV 𝒬 K Z i))
    (fun i j hij => hVmono i j hij) R H
  have c2 := chain_changes (fun i => Submodule.span ℚ (genU K B i)) hUmono R H
  have d1 : Module.finrank ℚ ((ι → ℚ) × (κ → ℚ)) = Fintype.card ι + Fintype.card κ := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card]
  rw [d1] at c1
  rw [Module.finrank_fintype_fun_eq_card] at c2
  push_cast at c1
  set A1 := (range H).filter fun r =>
    Submodule.span ℚ (genV 𝒬 K Z (r + R)) ≠ Submodule.span ℚ (genV 𝒬 K Z r)
  set A2 := (range H).filter fun r =>
    Submodule.span ℚ (genU K B (r + R)) ≠ Submodule.span ℚ (genU K B r)
  have hset : {r | r < H ∧
      (Submodule.span ℚ (genV 𝒬 K Z (r + R)) ≠ Submodule.span ℚ (genV 𝒬 K Z r) ∨
       Submodule.span ℚ (genU K B (r + R)) ≠ Submodule.span ℚ (genU K B r))} ⊆
      ((A1 ∪ A2 : Finset ℕ) : Set ℕ) := by
    rintro r ⟨hr, h | h⟩
    · exact mem_coe.mpr (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hr, h⟩))
    · exact mem_coe.mpr (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hr, h⟩))
  have hn := Set.ncard_le_ncard hset (finite_toSet _)
  rw [Set.ncard_coe_finset] at hn
  have hn' := hn.trans (card_union_le A1 A2)
  have hn'' : (Set.ncard {r | r < H ∧
      (Submodule.span ℚ (genV 𝒬 K Z (r + R)) ≠ Submodule.span ℚ (genV 𝒬 K Z r) ∨
       Submodule.span ℚ (genU K B (r + R)) ≠ Submodule.span ℚ (genU K B r))} : ℝ) ≤
      (A1.card : ℝ) + A2.card := by exact_mod_cast hn'
  linarith

/-- The spaces `V_i` increase: an old witness `m` is replaced by `6^(j-i) m`.  Only
`6 Z_i ≤ Z_(i+1)` is used, which holds for `Z_i = D A₀^(i+1)` with `A₀ ≥ 6`. -/
theorem spanV_mono (𝒬 : Set ((ι → ℚ) × (κ → ℚ))) (K : Submodule ℚ ((ι → ℚ) × (κ → ℚ)))
    (Z : ℕ → ℚ) (hZ : ∀ i, 6 * Z i ≤ Z (i + 1)) (i j : ℕ) (hij : i ≤ j) :
    Submodule.span ℚ (genV 𝒬 K Z i) ≤ Submodule.span ℚ (genV 𝒬 K Z j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine ih.trans (Submodule.span_mono ?_)
    rintro q ⟨hq, m, hm1, hm2⟩
    refine ⟨hq, fun k => 6 * m k, fun k => ?_, ?_⟩
    · push_cast
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 6)]
      linarith [hm1 k, hZ j]
    · have e : ((6 : ℚ) ^ (j + 1))⁻¹ • ic (fun k => 6 * m k) = ((6 : ℚ) ^ j)⁻¹ • ic m := by
        funext k
        show ((6 : ℚ) ^ (j + 1))⁻¹ * ((6 * m k : ℤ) : ℚ) = ((6 : ℚ) ^ j)⁻¹ * (m k : ℚ)
        push_cast
        rw [pow_succ, mul_inv, mul_assoc, ← mul_assoc ((6 : ℚ)⁻¹),
          inv_mul_cancel₀ (by norm_num : (6 : ℚ) ≠ 0), one_mul]
      rw [e]
      exact hm2

end

end OpenAI086.Manuscript.Stab

#print axioms OpenAI086.Manuscript.Stab.descent
#print axioms OpenAI086.Manuscript.Stab.discarded_heights
#print axioms OpenAI086.Manuscript.Stab.spanV_mono
