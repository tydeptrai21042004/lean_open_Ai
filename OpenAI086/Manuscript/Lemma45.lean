import OpenAI086.Manuscript.Gevrey
import OpenAI086.Section04_QuadraticCharts.ExactPhaseSplitting

/-!
# Lemma 4.5 (progression separation), one atom at a time (pp. 20–21)

For an atom `φ` read at `y_i = x + i t`, and two other slots `a ≠ b`, the paper writes
`φ(y_i) = ∑ c ψ_a(y_a) ψ_b(y_b) Q(t)`, absolutely convergent, with the coefficient mass of the
dyadic shell `T` at most `D T^(-q)`.

* `periodize`, `periodize_gev`: periodic extension of an amplitude supported in a small cube;
* `fourier_expansion`: its Fourier series, from the older `v23615_fourier_from_global_chains`,
  with the shell bounds;
* `phase_split`: the exact phase identity (the numbers `α_j` and `S = ∑ j² α_j`);
* `amp`: the coupled amplitude `ρ(d_a) ρ(d_b) ρ(d) E(…) χ(…)`, and `amp_gev`;
* `lattice_split`: inserting the partitions of unity and the equality cutoff;
* **`lemma_4_5_one`**: the expansion, its shell masses, and the three factors as atoms.

The two-atom statement is obtained in `Lemma45Pair.lean`.
-/

namespace OpenAI086.Manuscript.Chart

open Finset
open scoped Real BigOperators

noncomputable section

/-! ### Periodic extension -/

section Periodize

variable {J : Type*} [Fintype J]

/-- Reduce every coordinate to `[-1/2, 1/2]`. -/
def periodize (Φ : (J → ℝ) → ℂ) (x : J → ℝ) : ℂ := Φ fun j => x j - (round (x j) : ℝ)

theorem periodize_periodic (Φ : (J → ℝ) → ℂ) (x : J → ℝ) (m : J → ℤ) :
    periodize Φ (fun j => x j + (m j : ℝ)) = periodize Φ x := by
  unfold periodize
  congr 1
  funext j
  rw [round_add_intCast]
  push_cast
  ring

theorem periodize_eq (Φ : (J → ℝ) → ℂ) {x : J → ℝ} (hx : ∀ j, |x j| < 1 / 2) :
    periodize Φ x = Φ x := by
  unfold periodize
  congr 1
  funext j
  obtain ⟨h1, h2⟩ := abs_lt.1 (hx j)
  have h : round (x j) = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor
    · rw [Int.cast_zero]
      linarith
    · rw [Int.cast_zero]
      linarith
  rw [h, Int.cast_zero, sub_zero]

/-- Near every point the periodic extension is one translate of `Φ`. -/
theorem periodize_local {Φ : (J → ℝ) → ℂ} (hΦ : ∀ x, Φ x ≠ 0 → ∀ j, |x j| < 1 / 4)
    (x₀ : J → ℝ) :
    periodize Φ =ᶠ[nhds x₀] fun x => Φ (x + fun j => -(round (x₀ j) : ℝ)) := by
  filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
  have hd : ∀ j, |x j - x₀ j| < 1 / 4 := fun j => by
    have h1 : ‖(x - x₀) j‖ ≤ ‖x - x₀‖ := norm_le_pi_norm (x - x₀) j
    have h2 : ‖x - x₀‖ < 1 / 4 := by
      rw [← dist_eq_norm]
      exact hx
    exact lt_of_le_of_lt h1 h2
  by_cases hall : ∀ j, round (x j) = round (x₀ j)
  · show Φ (fun j => x j - (round (x j) : ℝ)) = _
    congr 1
    funext j
    show x j - (round (x j) : ℝ) = x j + -(round (x₀ j) : ℝ)
    rw [hall j]
    ring
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have h1 := abs_le.1 (abs_sub_round (x j))
    have h2 := abs_le.1 (abs_sub_round (x₀ j))
    have h3 := abs_lt.1 (hd j)
    have hsep : (round (x j) : ℝ) + 1 ≤ round (x₀ j) ∨ (round (x₀ j) : ℝ) + 1 ≤ round (x j) := by
      rcases lt_or_gt_of_ne hj with h | h
      · left
        exact_mod_cast h
      · right
        exact_mod_cast h
    have hL : Φ (fun j => x j - (round (x j) : ℝ)) = 0 := by
      by_contra h0
      have h4 : |x j - (round (x j) : ℝ)| < 1 / 4 := hΦ _ h0 j
      obtain ⟨h5, h6⟩ := abs_lt.1 h4
      rcases hsep with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have hR : Φ (x + fun j => -(round (x₀ j) : ℝ)) = 0 := by
      by_contra h0
      have h4 : |x j + -(round (x₀ j) : ℝ)| < 1 / 4 := hΦ _ h0 j
      obtain ⟨h5, h6⟩ := abs_lt.1 h4
      rcases hsep with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    show Φ (fun j => x j - (round (x j) : ℝ)) = _
    rw [hL, hR]

/-- **The periodic extension satisfies the same Gevrey bounds.** -/
theorem periodize_gev {g : ℕ} {A : ℝ} {Φ : (J → ℝ) → ℂ} (h : Gev g A Φ)
    (hΦ : ∀ x, Φ x ≠ 0 → ∀ j, |x j| < 1 / 4) : Gev g A (periodize Φ) := by
  constructor
  · intro n
    refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
    exact ((h.1 n).comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (periodize_local hΦ x₀)
  · intro k x₀
    have e := ((periodize_local hΦ x₀).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
    have e2 : iteratedFDeriv ℝ k (fun x => Φ (x + fun j => -(round (x₀ j) : ℝ))) x₀ =
        iteratedFDeriv ℝ k Φ (x₀ + fun j => -(round (x₀ j) : ℝ)) :=
      iteratedFDeriv_comp_add_right k _ x₀
    rw [e, e2]
    exact h.2 k _

end Periodize

/-! ### The Fourier expansion of a periodic Gevrey function -/

section Fourier

variable {J : Type*} [Fintype J]

/-- The derivative envelope of `Gev`. -/
def gB (g : ℕ) (A : ℝ) (p : ℕ) : ℝ := (A * ((p : ℝ) + 1)) ^ (g * (p + 1))

theorem gB_nonneg {g : ℕ} {A : ℝ} (hA : 0 ≤ A) (p : ℕ) : 0 ≤ gB g A p := by
  unfold gB
  positivity

/-- The mass constant of the older Fourier theorem in dimension `D+1`, tail power `q`. -/
def shellK (g : ℕ) (A : ℝ) (D q : ℕ) : ℝ :=
  (5 : ℝ) ^ (D + 1) * (gB g A 0 + gB g A (D + 1 + q) * 2 ^ (D + 1 + q))

theorem ep_eq_old (t : ℝ) : v115Phase t = ep t := by
  unfold v115Phase ep
  rw [mul_comm Complex.I]

/-- Embed `J` in `Fin (|J|+1)`; the last coordinate is a dummy, so that `J` may be empty. -/
def emb (j : J) : Fin (Fintype.card J + 1) := (Fintype.equivFin J j).castSucc

theorem slice_line {D : ℕ} (j : Fin (D + 1)) (z : UnitAddTorus (Fin D)) (x : ℝ) :
    v23615Slice j z x = x • (Pi.single j 1 : Fin (D + 1) → ℝ) + v23615Slice j z 0 := by
  funext i
  show v23615Slice j z x i = x * (Pi.single j 1 : Fin (D + 1) → ℝ) i + v23615Slice j z 0 i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · rw [Pi.single_eq_same]
    simp [v23615Slice]
  · rw [Pi.single_eq_of_ne (Fin.succAbove_ne j k)]
    simp [v23615Slice]

/-- **Fourier expansion.**  A `ℤ^J`-periodic function with Gevrey bounds is the sum of its
Fourier series, and the coefficients of the dyadic shell `n` have mass at most
`shellK / 2^(nq)`, for every `q`. -/
theorem fourier_expansion {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 0 ≤ A) {G : (J → ℝ) → ℂ}
    (hG : Gev g A G) (hper : ∀ x (m : J → ℤ), G (fun j => x j + (m j : ℝ)) = G x) :
    ∃ c : (Fin (Fintype.card J + 1) → ℤ) → ℂ,
      (∀ q n, ∑ v : V2367Shell (Fintype.card J + 1) n, ‖c v.1‖ ≤
        shellK g A (Fintype.card J) q / ((2 : ℝ) ^ n) ^ q) ∧
      Summable (fun ν => ‖c ν‖) ∧
      ∀ x, HasSum (fun ν => c ν * ∏ j, ep ((ν (emb j) : ℝ) * x j)) (G x) := by
  classical
  set D := Fintype.card J with hD
  -- the same function on `ℝ^(D+1)`
  set G' : (Fin (D + 1) → ℝ) → ℂ := fun X => G fun j => X (emb j) with hG'
  have hGev : Gev g A G' := pull_gev hg hA hG emb
  obtain ⟨f, hf⟩ := v23613_torus_descent G' (hGev.1 0).continuous
    fun X m => hper (fun j => X (emb j)) fun j => m (emb j)
  -- the coordinate derivative chains
  set B : Fin (D + 1) → ℕ → UnitAddTorus (Fin D) → ℝ → ℂ :=
    fun j p z x => iteratedDeriv p (fun t => G' (v23615Slice j z t)) x with hB
  have hslice : ∀ (j : Fin (D + 1)) (z : UnitAddTorus (Fin D)),
      (fun t => G' (v23615Slice j z t)) =
        fun t : ℝ => G' (t • (Pi.single j 1 : Fin (D + 1) → ℝ) + v23615Slice j z 0) := by
    intro j z
    funext t
    rw [slice_line j z t]
  have hbase : ∀ j z (x : ℝ), B j 0 z x = f (j.insertNth (x : UnitAddCircle) z) := by
    intro j z x
    simp only [hB]
    rw [iteratedDeriv_zero, ← v23615_slice_lift j z x, hf]
  have hd : ∀ j p z x, HasDerivAt (B j p z) (B j (p + 1) z x) x := by
    intro j p z x
    have hs : ContDiff ℝ ((p + 1 : ℕ)) fun t => G' (v23615Slice j z t) := by
      rw [hslice]
      exact (hGev.1 (p + 1)).comp ((contDiff_id.smul contDiff_const).add contDiff_const)
    have h1 : Differentiable ℝ (iteratedDeriv p fun t => G' (v23615Slice j z t)) :=
      ContDiff.differentiable_iteratedDeriv p hs (by exact_mod_cast Nat.lt_succ_self p)
    have h2 := (h1 x).hasDerivAt
    simp only [hB]
    rw [iteratedDeriv_succ]
    exact h2
  have hsingle : ∀ j : Fin (D + 1), ‖(Pi.single j 1 : Fin (D + 1) → ℝ)‖ ≤ 1 := by
    intro j
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases h : i = j
    · subst h
      rw [Pi.single_eq_same, norm_one]
    · rw [Pi.single_eq_of_ne h, norm_zero]
      exact zero_le_one
  have hb : ∀ j p z x, ‖B j p z x‖ ≤ gB g A p := by
    intro j p z x
    simp only [hB]
    rw [hslice, v23616_affine_deriv G' _ _ hGev.1 p x]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have h1 : ∏ _i : Fin p, ‖(Pi.single j 1 : Fin (D + 1) → ℝ)‖ ≤ 1 := by
      rw [prod_const]
      exact pow_le_one₀ (norm_nonneg _) (hsingle j)
    calc _ ≤ ‖iteratedFDeriv ℝ p G' _‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ _ := by
          rw [mul_one]
          exact hGev.2 p _
  have hfb : ∀ X, ‖f X‖ ≤ gB g A 0 := by
    intro X
    have e : X = fun i => ((v23615RealLift (X i) : ℝ) : UnitAddCircle) := by
      funext i
      exact (v23615_real_lift (X i)).symm
    rw [e, hf]
    have h := hGev.2 0 fun i => v23615RealLift (X i)
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  obtain ⟨hshell, hsum, _, _⟩ := v23615_fourier_from_global_chains D f B (gB g A)
    (gB_nonneg hA) hfb hbase hd hb
  refine ⟨fun ν => UnitAddTorus.mFourierCoeff f ν, hshell, hsum, fun x => ?_⟩
  -- evaluate at the point with dummy coordinate zero
  set X : Fin (D + 1) → ℝ :=
    Fin.snoc (α := fun _ => ℝ) (fun k : Fin D => x ((Fintype.equivFin J).symm k)) 0 with hX
  have hXe : ∀ j, X (emb j) = x j := by
    intro j
    simp only [hX, emb]
    rw [Fin.snoc_castSucc, Equiv.symm_apply_apply]
  have hXl : X (Fin.last D) = 0 := by
    simp only [hX]
    rw [Fin.snoc_last]
  have hval : f (fun i => (X i : UnitAddCircle)) = G x := by
    rw [hf]
    show G (fun j => X (emb j)) = G x
    congr 1
    funext j
    exact hXe j
  have hterm : ∀ ν : Fin (D + 1) → ℤ,
      UnitAddTorus.mFourier ν (fun i => (X i : UnitAddCircle)) =
        ∏ j, ep ((ν (emb j) : ℝ) * x j) := by
    intro ν
    rw [v2364_torus_real_lift, Fin.prod_univ_castSucc, hXl, mul_zero, ep_eq_old, ep_zero, mul_one,
      ← Equiv.prod_comp (Fintype.equivFin J)]
    refine prod_congr rfl fun j _ => ?_
    rw [ep_eq_old]
    show ep ((ν (emb j) : ℝ) * X (emb j)) = _
    rw [hXe]
  have hpt := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (Summable.of_norm_bounded hsum fun _ => le_rfl) fun i => (X i : UnitAddCircle)
  rw [hval] at hpt
  refine hpt.congr_fun ?_
  intro ν
  rw [← hterm ν]
  rfl

end Fourier

/-! ### The exact phase identity -/

section Algebra

variable {ι : Type*} [Fintype ι]

/-- `α_a`, for the slot `i` separated into slots `a, b`. -/
def alA (i a b : ℤ) : ℚ := ((i - b : ℤ) : ℚ) / ((b - a : ℤ) : ℚ)

/-- `α_b`. -/
def alB (i a b : ℤ) : ℚ := ((a - i : ℤ) : ℚ) / ((b - a : ℤ) : ℚ)

/-- `S = ∑ j² α_j = (i-a)(i-b)`. -/
def alS (i a b : ℤ) : ℚ := (((i - a) * (i - b) : ℤ) : ℚ)

/-- The two defining relations and the value of `S`. -/
theorem al_relations {i a b : ℤ} (hab : a ≠ b) :
    1 + alA i a b + alB i a b = 0 ∧ (i : ℚ) + a * alA i a b + b * alB i a b = 0 ∧
      (i : ℚ) ^ 2 + (a : ℚ) ^ 2 * alA i a b + (b : ℚ) ^ 2 * alB i a b = alS i a b := by
  have h : ((b : ℚ) - a) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  unfold alA alB alS
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> first | (field_simp; done) | (field_simp; ring)

/-- The same relations over the reals. -/
theorem al_real {i a b : ℤ} (hab : a ≠ b) :
    (1 : ℝ) + (alA i a b : ℝ) + (alB i a b : ℝ) = 0 ∧
      (i : ℝ) + a * (alA i a b : ℝ) + b * (alB i a b : ℝ) = 0 ∧
        (i : ℝ) ^ 2 + (a : ℝ) ^ 2 * (alA i a b : ℝ) + (b : ℝ) ^ 2 * (alB i a b : ℝ) =
          (alS i a b : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := al_relations (i := i) hab
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem qf_smul_mat (q : ℚ) (C : Matrix ι ι ℚ) (x y : ι → ℝ) : qf (q • C) x y = q * qf C x y := by
  unfold qf
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : (q • C) i j = q * C i j := rfl
  rw [e, Rat.cast_mul]
  ring

/-- The scalar form of the identity: `A₀, D₀, K, L` are the pairings of `θ` with
`d_a, d, k_i, k_b`. -/
theorem scalar_split {lam β x t A₀ D₀ K L i a b α₁ α₂ S : ℝ} (h1 : 1 + α₁ + α₂ = 0)
    (h2 : i + a * α₁ + b * α₂ = 0) (h3 : i ^ 2 + a ^ 2 * α₁ + b ^ 2 * α₂ = S) :
    lam * (x + i * t) ^ 2 + β * (x + i * t) + (x + i * t) * (A₀ + (i - a) * D₀ + K) =
      (-α₁ * lam * (x + a * t) ^ 2 + -α₁ * (β + K) * (x + a * t) +
          -α₁ * ((x + a * t) * A₀)) +
        (-α₂ * lam * (x + b * t) ^ 2 + (-α₂ * (β + K) + α₂ * L) * (x + b * t) +
          -α₂ * ((x + b * t) * (A₀ + (b - a) * D₀ + L))) +
        (S * lam * t ^ 2 + 0 * t + S * (t * D₀)) := by
  have e1 : α₁ = -1 - α₂ := by linarith
  have e2 : i = a + a * α₂ - b * α₂ := by
    rw [e1] at h2
    linarith
  rw [← h3, e1, e2]
  ring

/-- `q_φ(k) = θ·(C k)` for an integer vector `k`. -/
def qk (φ : Atom ι) (k : ι → ℤ) : ℝ := qf φ.C φ.θ (lat k)

/-- The smooth amplitude of the separated factors: a fixed bump times a Fourier mode. -/
def wave (p : ι → ℤ) (w : ι → ℝ) : ℂ := bump w * ep (∑ j, (p j : ℝ) * (w j / 8))

/-- The factor `ψ_a`. -/
def atomA (φ : Atom ι) (i a b : ℤ) (ki : ι → ℤ) (p : ι → ℤ) : Atom ι where
  lam := -(alA i a b : ℝ) * φ.lam
  β := -(alA i a b : ℝ) * (φ.β + qk φ ki)
  θ := φ.θ
  C := (-alA i a b) • φ.C
  χ := wave p
  c := 1

/-- The factor `ψ_b`. -/
def atomB (φ : Atom ι) (i a b : ℤ) (ki kb : ι → ℤ) (p : ι → ℤ) : Atom ι where
  lam := -(alB i a b : ℝ) * φ.lam
  β := -(alB i a b : ℝ) * (φ.β + qk φ ki) + (alB i a b : ℝ) * qk φ kb
  θ := φ.θ
  C := (-alB i a b) • φ.C
  χ := wave p
  c := 1

/-- The factor `Q(t)`. -/
def atomT (φ : Atom ι) (i a b : ℤ) (p : ι → ℤ) : Atom ι where
  lam := (alS i a b : ℝ) * φ.lam
  β := 0
  θ := φ.θ
  C := alS i a b • φ.C
  χ := wave p
  c := 1

/-- The phase of one summand of an atom, at the lift `w`. -/
def ph (ψ : Atom ι) (y : ℝ) (w : ι → ℝ) : ℝ := ψ.lam * y ^ 2 + ψ.β * y + qf ψ.C (ψ.hv y) w

/-- **The exact phase identity of p. 20**, for real lifts with `d_b = d_a + (b-a) d + k_b`. -/
theorem phase_split (φ : Atom ι) {i a b : ℤ} (hab : a ≠ b) (ki kb p p' p'' : ι → ℤ) (x t : ℝ)
    (da db d : ι → ℝ) (hdb : db = da + ((b : ℝ) - a) • d + lat kb) :
    ph φ (x + i * t) (da + ((i : ℝ) - a) • d + lat ki) =
      ph (atomA φ i a b ki p) (x + a * t) da + ph (atomB φ i a b ki kb p') (x + b * t) db +
        ph (atomT φ i a b p'') t d := by
  obtain ⟨h1, h2, h3⟩ := al_real (i := i) hab
  have hl : ∀ (y : ℝ) (w : ι → ℝ), qf φ.C (φ.hv y) w = y * qf φ.C φ.θ w :=
    fun y w => qf_smul_left φ.C y φ.θ w
  have hs : ∀ (s : ℝ) (w : ι → ℝ), qf φ.C φ.θ (s • w) = s * qf φ.C φ.θ w := by
    intro s w
    have e : s • w = fun j => w j * s := by
      funext j
      show s * w j = w j * s
      ring
    rw [e, qf_smul_right]
  have ei : ph φ (x + i * t) (da + ((i : ℝ) - a) • d + lat ki) =
      φ.lam * (x + i * t) ^ 2 + φ.β * (x + i * t) +
        (x + i * t) * (qf φ.C φ.θ da + ((i : ℝ) - a) * qf φ.C φ.θ d + qk φ ki) := by
    unfold ph qk
    rw [hl, qf_add_right, qf_add_right, hs]
  have ea : ph (atomA φ i a b ki p) (x + a * t) da =
      -(alA i a b : ℝ) * φ.lam * (x + a * t) ^ 2 +
        -(alA i a b : ℝ) * (φ.β + qk φ ki) * (x + a * t) +
          -(alA i a b : ℝ) * ((x + a * t) * qf φ.C φ.θ da) := by
    show -(alA i a b : ℝ) * φ.lam * (x + a * t) ^ 2 +
        -(alA i a b : ℝ) * (φ.β + qk φ ki) * (x + a * t) +
          qf ((-alA i a b) • φ.C) (φ.hv (x + a * t)) da = _
    rw [qf_smul_mat, hl, Rat.cast_neg]
  have eb : ph (atomB φ i a b ki kb p') (x + b * t) db =
      -(alB i a b : ℝ) * φ.lam * (x + b * t) ^ 2 +
        (-(alB i a b : ℝ) * (φ.β + qk φ ki) + (alB i a b : ℝ) * qk φ kb) * (x + b * t) +
          -(alB i a b : ℝ) * ((x + b * t) *
            (qf φ.C φ.θ da + ((b : ℝ) - a) * qf φ.C φ.θ d + qk φ kb)) := by
    show -(alB i a b : ℝ) * φ.lam * (x + b * t) ^ 2 +
        (-(alB i a b : ℝ) * (φ.β + qk φ ki) + (alB i a b : ℝ) * qk φ kb) * (x + b * t) +
          qf ((-alB i a b) • φ.C) (φ.hv (x + b * t)) db = _
    rw [qf_smul_mat, hl, Rat.cast_neg, hdb, qf_add_right, qf_add_right, hs]
    rfl
  have et : ph (atomT φ i a b p'') t d =
      (alS i a b : ℝ) * φ.lam * t ^ 2 + 0 * t + (alS i a b : ℝ) * (t * qf φ.C φ.θ d) := by
    show (alS i a b : ℝ) * φ.lam * t ^ 2 + 0 * t + qf (alS i a b • φ.C) (φ.hv t) d = _
    rw [qf_smul_mat, hl]
  rw [ei, ea, eb, et]
  exact scalar_split h1 h2 h3

/-- An atom with unit constant and support radius two, as a finite sum. -/
theorem eval_sum (ψ : Atom ι) (hc : ψ.c = 1) (hs : Supp ψ.χ 2) (y : ℝ) :
    ψ.eval y = ∑ n ∈ box (ψ.hv y) 2, ψ.χ (ψ.hv y - lat n) * ep (ph ψ y (ψ.hv y - lat n)) := by
  unfold Atom.eval
  rw [hc, one_mul, tsum_term hs, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold termU ph
  rw [ep_add (ψ.lam * y ^ 2 + ψ.β * y)]
  ring

theorem wave_supp (p : ι → ℤ) : Supp (wave p) 2 := fun _ hw j =>
  bump_support (left_ne_zero_of_mul hw) j

theorem lat_sub (n m : ι → ℤ) : lat (n - m) = lat n - lat m := by
  funext i
  show ((n i - m i : ℤ) : ℝ) = (n i : ℝ) - (m i : ℝ)
  push_cast
  rfl

theorem ep_sum {J : Type*} (s : Finset J) (f : J → ℝ) : ∏ j ∈ s, ep (f j) = ep (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, ep_zero]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ep_add, ih]

end Algebra

/-! ### The coupled amplitude -/

section Amplitude

variable {ι : Type*} [Fintype ι]

/-- The first, second and third block of a point of `(ℝ^ι)³`. -/
abbrev T3 (ι : Type*) := ι ⊕ ι ⊕ ι

def inA (j : ι) : T3 ι := Sum.inl j
def inB (j : ι) : T3 ι := Sum.inr (Sum.inl j)
def inT (j : ι) : T3 ι := Sum.inr (Sum.inr j)

/-- The coupled amplitude in the three lifts `(d_a, d_b, d)`. -/
def amp (φ : Atom ι) (i a b : ℤ) (ki kb : ι → ℤ) (z : T3 ι → ℝ) : ℂ :=
  rho (resL inA z) * rho (resL inB z) * rho (resL inT z) *
    rho ((resL inB - resL inA - ((b : ℝ) - a) • resL inT) z + -lat kb) *
      φ.χ ((resL inA + ((i : ℝ) - a) • resL inT) z + lat ki)

theorem amp_support {φ : Atom ι} {i a b : ℤ} {ki kb : ι → ℤ} {z : T3 ι → ℝ}
    (h : amp φ i a b ki kb z ≠ 0) (j : T3 ι) : |z j| < 1 := by
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  rcases j with j | j | j
  · exact rho_support (left_ne_zero_of_mul (left_ne_zero_of_mul h1)) j
  · exact rho_support (right_ne_zero_of_mul (left_ne_zero_of_mul h1)) j
  · exact rho_support (right_ne_zero_of_mul h1) j

/-- The Gevrey constant of the rescaled coupled amplitude. -/
def ampC (d H : ℕ) : ℝ :=
  4 * (4 * (4 * (4 * cutC d * cutC d) * cutC d) * (cutC d * 5)) * ((H : ℝ) * 4) * 8

theorem one_le_ampC (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : 1 ≤ ampC d H := by
  have h1 := one_le_cutC d
  have h2 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have a1 : (1 : ℝ) ≤ 4 * cutC d * cutC d := by nlinarith
  have a2 : (1 : ℝ) ≤ 4 * (4 * cutC d * cutC d) * cutC d := by nlinarith
  have a3 : (1 : ℝ) ≤ 4 * (4 * (4 * cutC d * cutC d) * cutC d) * (cutC d * 5) := by nlinarith
  have a4 : (1 : ℝ) ≤ 4 * (4 * (4 * (4 * cutC d * cutC d) * cutC d) * (cutC d * 5)) *
      ((H : ℝ) * 4) := by nlinarith
  unfold ampC
  linarith

/-- The amplitude, with lifts measured in units of the period `8`. -/
def amp8 (φ : Atom ι) (i a b : ℤ) (ki kb : ι → ℤ) (z : T3 ι → ℝ) : ℂ :=
  amp φ i a b ki kb ((8 : ℝ) • z)

theorem amp8_support {φ : Atom ι} {i a b : ℤ} {ki kb : ι → ℤ} (z : T3 ι → ℝ)
    (h : amp8 φ i a b ki kb z ≠ 0) (j : T3 ι) : |z j| < 1 / 4 := by
  have h1 : |8 * z j| < 1 := amp_support h j
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
  linarith

theorem amp8_gev {g H : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {i a b : ℤ}
    (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) (ki kb : ι → ℤ) :
    Gev g (ampC (Fintype.card ι) H) (amp8 φ i a b ki kb) := by
  have hg1 : 1 ≤ g := by omega
  set c := cutC (Fintype.card ι) with hc
  have hc1 : 1 ≤ c := one_le_cutC _
  have hc0 : 0 ≤ c := by linarith
  have hH1 : (1 : ℝ) ≤ H := by
    have := hφ.base
    exact_mod_cast (by omega : 1 ≤ H)
  have hba' : |(b : ℝ) - a| ≤ 3 := by exact_mod_cast hba
  have hia' : |(i : ℝ) - a| ≤ 3 := by exact_mod_cast hia
  have gA : Gev g c fun z : T3 ι → ℝ => rho (resL inA z) :=
    pull_gev hg1 hc0 (rho_gev hg) (inA : ι → T3 ι)
  have gB' : Gev g c fun z : T3 ι → ℝ => rho (resL inB z) :=
    pull_gev hg1 hc0 (rho_gev hg) (inB : ι → T3 ι)
  have gT : Gev g c fun z : T3 ι → ℝ => rho (resL inT z) :=
    pull_gev hg1 hc0 (rho_gev hg) (inT : ι → T3 ι)
  have nA := resL_norm (inA : ι → T3 ι)
  have nB := resL_norm (inB : ι → T3 ι)
  have nT := resL_norm (inT : ι → T3 ι)
  have nsm : ∀ s : ℝ, |s| ≤ 3 → ‖s • resL (inT : ι → T3 ι)‖ ≤ 3 := by
    intro s hs
    rw [norm_smul, Real.norm_eq_abs]
    calc |s| * ‖resL (inT : ι → T3 ι)‖ ≤ 3 * 1 :=
          mul_le_mul hs nT (norm_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  have nE : ‖resL (inB : ι → T3 ι) - resL inA - ((b : ℝ) - a) • resL inT‖ ≤ 5 := by
    have e1 := norm_sub_le (resL (inB : ι → T3 ι) - resL inA) (((b : ℝ) - a) • resL inT)
    have e2 := norm_sub_le (resL (inB : ι → T3 ι)) (resL inA)
    have e3 := nsm _ hba'
    linarith
  have nX : ‖resL (inA : ι → T3 ι) + ((i : ℝ) - a) • resL inT‖ ≤ 4 := by
    have e1 := norm_add_le (resL (inA : ι → T3 ι)) (((i : ℝ) - a) • resL inT)
    have e3 := nsm _ hia'
    linarith
  have gE := (rho_gev (ι := ι) hg).comp_affine hg1 hc0 (by norm_num : (1 : ℝ) ≤ 5) _ nE (-lat kb)
  have gX := hφ.gev.comp_affine hg1 (by linarith) (by norm_num : (1 : ℝ) ≤ 4) _ nX (lat ki)
  have a1 : (1 : ℝ) ≤ 4 * c * c := by nlinarith
  have a2 : (1 : ℝ) ≤ 4 * (4 * c * c) * c := by nlinarith
  have a3 : (1 : ℝ) ≤ 4 * (4 * (4 * c * c) * c) * (c * 5) := by nlinarith
  have hamp : Gev g (4 * (4 * (4 * (4 * c * c) * c) * (c * 5)) * ((H : ℝ) * 4))
      (amp φ i a b ki kb) :=
    (((gA.mul hg1 hc1 hc1 gB').mul hg1 a1 hc1 gT).mul hg1 a2 (by linarith) gE).mul hg1 a3
      (by linarith) gX
  have n8 : ‖(8 : ℝ) • ContinuousLinearMap.id ℝ (T3 ι → ℝ)‖ ≤ 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    calc 8 * ‖ContinuousLinearMap.id ℝ (T3 ι → ℝ)‖ ≤ 8 * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)
      _ = 8 := by norm_num
  have a4 : 0 ≤ 4 * (4 * (4 * (4 * c * c) * c) * (c * 5)) * ((H : ℝ) * 4) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have h8 := hamp.comp_affine hg1 a4 (by norm_num : (1 : ℝ) ≤ 8) _ n8 0
  have e : (fun z : T3 ι → ℝ =>
      amp φ i a b ki kb (((8 : ℝ) • ContinuousLinearMap.id ℝ (T3 ι → ℝ)) z + 0)) =
        amp8 φ i a b ki kb := by
    funext z
    rw [add_zero]
    rfl
  rw [e] at h8
  exact h8

/-- **The separated Fourier expansion of the coupled amplitude**, valid at every point. -/
theorem amp_expansion {g H : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {i a b : ℤ}
    (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) (ki kb : ι → ℤ) :
    ∃ c : (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ,
      (∀ q n, ∑ v : V2367Shell (Fintype.card (T3 ι) + 1) n, ‖c v.1‖ ≤
        shellK g (ampC (Fintype.card ι) H) (Fintype.card (T3 ι)) q / ((2 : ℝ) ^ n) ^ q) ∧
      Summable (fun ν => ‖c ν‖) ∧
      ∀ z : T3 ι → ℝ, HasSum (fun ν => c ν *
        (wave (fun j => ν (emb (inA j))) (resL inA z) *
          (wave (fun j => ν (emb (inB j))) (resL inB z) *
            wave (fun j => ν (emb (inT j))) (resL inT z)))) (amp φ i a b ki kb z) := by
  have hH := hφ.base
  have hC : 0 ≤ ampC (Fintype.card ι) H :=
    zero_le_one.trans (one_le_ampC _ (by omega))
  obtain ⟨c, h1, h2, h3⟩ := fourier_expansion (by omega : 1 ≤ g) hC
    (periodize_gev (amp8_gev hg hφ hba hia ki kb) amp8_support)
    (periodize_periodic (amp8 φ i a b ki kb))
  refine ⟨c, h1, h2, fun z => ?_⟩
  set B : ℂ := bump (resL inA z) * (bump (resL inB z) * bump (resL inT z)) with hB
  have h4 := (h3 fun j => z j / 8).mul_right B
  have hval : periodize (amp8 φ i a b ki kb) (fun j => z j / 8) * B = amp φ i a b ki kb z := by
    have hback : amp8 φ i a b ki kb (fun j => z j / 8) = amp φ i a b ki kb z := by
      show amp φ i a b ki kb ((8 : ℝ) • fun j => z j / 8) = _
      congr 1
      funext j
      show 8 * (z j / 8) = z j
      ring
    by_cases hB0 : B = 0
    · have h0 : amp φ i a b ki kb z = 0 := by
        by_contra hne
        have hz := amp_support hne
        have b1 : bump (resL inA z) = 1 := bump_one fun j => (hz (inA j)).le
        have b2 : bump (resL inB z) = 1 := bump_one fun j => (hz (inB j)).le
        have b3 : bump (resL inT z) = 1 := bump_one fun j => (hz (inT j)).le
        rw [hB, b1, b2, b3, mul_one, mul_one] at hB0
        exact one_ne_zero hB0
      rw [hB0, mul_zero, h0]
    · have c1 := left_ne_zero_of_mul hB0
      have c2 := left_ne_zero_of_mul (right_ne_zero_of_mul hB0)
      have c3 := right_ne_zero_of_mul (right_ne_zero_of_mul hB0)
      have hz : ∀ j, |z j| ≤ 2 := by
        intro j
        rcases j with j | j | j
        · exact bump_support c1 j
        · exact bump_support c2 j
        · exact bump_support c3 j
      have hz8 : ∀ j, |z j / 8| < 1 / 2 := fun j => by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith [hz j]
      rw [periodize_eq _ hz8, hback]
      by_cases h0 : amp φ i a b ki kb z = 0
      · rw [h0, zero_mul]
      · have hz1 := amp_support h0
        have b1 : bump (resL inA z) = 1 := bump_one fun j => (hz1 (inA j)).le
        have b2 : bump (resL inB z) = 1 := bump_one fun j => (hz1 (inB j)).le
        have b3 : bump (resL inT z) = 1 := bump_one fun j => (hz1 (inT j)).le
        rw [hB, b1, b2, b3, mul_one, mul_one, mul_one]
  rw [hval] at h4
  refine h4.congr_fun fun ν => ?_
  have hp : ∏ j : T3 ι, ep ((ν (emb j) : ℝ) * (z j / 8)) =
      ep (∑ j, (ν (emb (inA j)) : ℝ) * (z (inA j) / 8)) *
        (ep (∑ j, (ν (emb (inB j)) : ℝ) * (z (inB j) / 8)) *
          ep (∑ j, (ν (emb (inT j)) : ℝ) * (z (inT j) / 8))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ep_sum, ep_sum, ep_sum]
    rfl
  show _ = c ν * (∏ j : T3 ι, ep ((ν (emb j) : ℝ) * (z j / 8))) * B
  rw [hp, hB]
  show c ν * ((bump (resL inA z) * ep (∑ j, (ν (emb (inA j)) : ℝ) * (z (inA j) / 8))) *
    ((bump (resL inB z) * ep (∑ j, (ν (emb (inB j)) : ℝ) * (z (inB j) / 8))) *
      (bump (resL inT z) * ep (∑ j, (ν (emb (inT j)) : ℝ) * (z (inT j) / 8))))) = _
  ring

end Amplitude

/-! ### Inserting the partitions of unity -/

section Lattice

variable {ι : Type*} [Fintype ι]

/-- The lifts at `(y_a, y_b, t)` for the lattice points `M = (m_a, m_b, m)`. -/
def lifts (φ : Atom ι) (a b : ℤ) (x t : ℝ) (M : (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) : T3 ι → ℝ :=
  Sum.elim (φ.hv (x + a * t) - lat M.1)
    (Sum.elim (φ.hv (x + b * t) - lat M.2.1) (φ.hv t - lat M.2.2))

/-- The active lattice points. -/
def actM (φ : Atom ι) (a b : ℤ) (x t : ℝ) : Finset ((ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :=
  box (φ.hv (x + a * t)) 2 ×ˢ (box (φ.hv (x + b * t)) 2 ×ˢ box (φ.hv t) 2)

/-- The bounded integral choices `(k_i, k_b)`. -/
def cube (ι : Type*) [Fintype ι] (H : ℕ) : Finset (ι → ℤ) :=
  letI := Classical.decEq ι
  Fintype.piFinset fun _ => Icc (-((H : ℤ) + 5)) ((H : ℤ) + 5)

theorem mem_cube {H : ℕ} {k : ι → ℤ} : k ∈ cube ι H ↔ ∀ j, |k j| ≤ (H : ℤ) + 5 := by
  unfold cube
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun j => by rw [mem_Icc, abs_le]

theorem cube_card (H : ℕ) : (cube ι H).card = (2 * H + 11) ^ Fintype.card ι := by
  unfold cube
  rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]
  congr 1
  omega

/-- The phase of the three separated factors. -/
def ph3 (φ : Atom ι) (i a b : ℤ) (k : (ι → ℤ) × (ι → ℤ)) (x t : ℝ) (w : T3 ι → ℝ) : ℂ :=
  ep (ph (atomA φ i a b k.1 0) (x + a * t) (resL inA w)) *
    (ep (ph (atomB φ i a b k.1 k.2 0) (x + b * t) (resL inB w)) *
      ep (ph (atomT φ i a b 0) t (resL inT w)))

/-- **For fixed `(m_a, m_b, m)`, the sum over `(k_i, k_b)` restores the sum over `m_i`.** -/
theorem inner_sum {H : ℕ} {φ : Atom ι} (hs : Supp φ.χ H) {i a b : ℤ} (hab : a ≠ b)
    (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) (x t : ℝ) (M : (ι → ℤ) × (ι → ℤ) × (ι → ℤ)) :
    ∑ k ∈ cube ι H ×ˢ cube ι H,
        amp φ i a b k.1 k.2 (lifts φ a b x t M) * ph3 φ i a b k x t (lifts φ a b x t M) =
      rho (φ.hv (x + a * t) - lat M.1) * rho (φ.hv (x + b * t) - lat M.2.1) *
        rho (φ.hv t - lat M.2.2) *
          (ep (φ.lam * (x + i * t) ^ 2 + φ.β * (x + i * t)) *
            ∑' n, termU φ.χ φ.C (φ.hv (x + i * t)) n) := by
  classical
  obtain ⟨ma, mb, m⟩ := M
  dsimp only
  have hba' : |(b : ℝ) - a| ≤ 3 := by exact_mod_cast hba
  have hia' : |(i : ℝ) - a| ≤ 3 := by exact_mod_cast hia
  set da := φ.hv (x + a * t) - lat ma with hda
  set db := φ.hv (x + b * t) - lat mb with hdb
  set d := φ.hv t - lat m with hd
  have hamp : ∀ k : (ι → ℤ) × (ι → ℤ), amp φ i a b k.1 k.2 (lifts φ a b x t (ma, mb, m)) =
      rho da * rho db * rho d * rho (db - da - ((b : ℝ) - a) • d + -lat k.2) *
        φ.χ (da + ((i : ℝ) - a) • d + lat k.1) := fun k => rfl
  have hph : ∀ k : (ι → ℤ) × (ι → ℤ), ph3 φ i a b k x t (lifts φ a b x t (ma, mb, m)) =
      ep (ph (atomA φ i a b k.1 0) (x + a * t) da) *
        (ep (ph (atomB φ i a b k.1 k.2 0) (x + b * t) db) *
          ep (ph (atomT φ i a b 0) t d)) := fun k => rfl
  simp only [hamp, hph]
  by_cases hr : rho da * rho db * rho d = 0
  · rw [hr, zero_mul]
    refine sum_eq_zero fun k _ => ?_
    rw [zero_mul, zero_mul, zero_mul]
  have ha1 := rho_support (left_ne_zero_of_mul (left_ne_zero_of_mul hr))
  have hb1 := rho_support (right_ne_zero_of_mul (left_ne_zero_of_mul hr))
  have ht1 := rho_support (right_ne_zero_of_mul hr)
  have hmul3 : ∀ {s : ℝ} (j : ι), |s| ≤ 3 → |s * d j| ≤ 3 := by
    intro s j hs3
    rw [abs_mul]
    calc |s| * |d j| ≤ 3 * 1 := mul_le_mul hs3 (ht1 j).le (abs_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  -- the forced value of `k_b`
  set k0 : ι → ℤ := fun j => ma j + (b - a) * m j - mb j with hk0
  have hk0lat : db - da - ((b : ℝ) - a) • d = lat k0 := by
    funext j
    show (φ.θ j * (x + b * t) - (mb j : ℝ)) - (φ.θ j * (x + a * t) - (ma j : ℝ)) -
      ((b : ℝ) - a) * (φ.θ j * t - (m j : ℝ)) = ((ma j + (b - a) * m j - mb j : ℤ) : ℝ)
    push_cast
    ring
  have hk0mem : k0 ∈ cube ι H := by
    refine mem_cube.2 fun j => ?_
    have e : (k0 j : ℝ) = db j - da j - ((b : ℝ) - a) * d j := (congrFun hk0lat j).symm
    have h1 := abs_lt.1 (ha1 j)
    have h2 := abs_lt.1 (hb1 j)
    have h3 := abs_le.1 (hmul3 j hba')
    have h4 : |(k0 j : ℝ)| ≤ (H : ℝ) + 5 := by
      rw [e]
      have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
      exact abs_le.2 ⟨by linarith [h1.2, h2.1, h3.2], by linarith [h1.1, h2.2, h3.1]⟩
    exact_mod_cast h4
  have hdb' : db = da + ((b : ℝ) - a) • d + lat k0 := by
    rw [← hk0lat]
    abel
  refine (sum_product _ _ _).trans ?_
  -- collapse the `k_b` sum
  have hcol : ∀ ki ∈ cube ι H, ∑ kb ∈ cube ι H,
      rho da * rho db * rho d * rho (db - da - ((b : ℝ) - a) • d + -lat kb) *
        φ.χ (da + ((i : ℝ) - a) • d + lat ki) *
        (ep (ph (atomA φ i a b ki 0) (x + a * t) da) *
          (ep (ph (atomB φ i a b ki kb 0) (x + b * t) db) *
            ep (ph (atomT φ i a b 0) t d))) =
      rho da * rho db * rho d * (φ.χ (da + ((i : ℝ) - a) • d + lat ki) *
        ep (ph φ (x + i * t) (da + ((i : ℝ) - a) • d + lat ki))) := by
    intro ki _
    rw [sum_eq_single k0]
    · have e1 : db - da - ((b : ℝ) - a) • d + -lat k0 = 0 := by
        rw [hk0lat]
        exact add_neg_cancel _
      rw [e1, rho_zero, phase_split φ hab ki k0 0 0 0 x t da db d hdb', ep_add, ep_add]
      ring
    · intro kb _ hne
      have e1 : db - da - ((b : ℝ) - a) • d + -lat kb = lat (k0 - kb) := by
        rw [hk0lat, lat_sub, sub_eq_add_neg]
      rw [e1, rho_lat (sub_ne_zero.2 (Ne.symm hne))]
      ring
    · intro h
      exact absurd hk0mem h
  refine (sum_congr rfl hcol).trans ?_
  rw [← mul_sum]
  congr 1
  -- reindex `m_i = m_a + (i-a) m - k_i`
  set c0 : ι → ℤ := fun j => ma j + (i - a) * m j with hc0
  have hlift : ∀ ki : ι → ℤ, φ.hv (x + i * t) - lat (c0 - ki) =
      da + ((i : ℝ) - a) • d + lat ki := by
    intro ki
    funext j
    show φ.θ j * (x + i * t) - ((ma j + (i - a) * m j - ki j : ℤ) : ℝ) =
      (φ.θ j * (x + a * t) - (ma j : ℝ)) + ((i : ℝ) - a) * (φ.θ j * t - (m j : ℝ)) + (ki j : ℝ)
    push_cast
    ring
  rw [← Equiv.tsum_eq (Equiv.subLeft c0) (termU φ.χ φ.C (φ.hv (x + i * t))),
    tsum_eq_sum (s := cube ι H), mul_sum]
  · refine sum_congr rfl fun ki _ => ?_
    show _ = ep _ * (φ.χ (φ.hv (x + i * t) - lat (c0 - ki)) *
      ep (qf φ.C (φ.hv (x + i * t)) (φ.hv (x + i * t) - lat (c0 - ki))))
    rw [hlift ki]
    unfold ph
    rw [ep_add (φ.lam * (x + i * t) ^ 2 + φ.β * (x + i * t))]
    ring
  · intro ki hki
    by_contra h
    apply hki
    have h1 : φ.χ (φ.hv (x + i * t) - lat (c0 - ki)) ≠ 0 := left_ne_zero_of_mul h
    rw [hlift ki] at h1
    refine mem_cube.2 fun j => ?_
    have h2 := abs_le.1 (hs _ h1 j)
    have e : (da + ((i : ℝ) - a) • d + lat ki) j = da j + ((i : ℝ) - a) * d j + (ki j : ℝ) := rfl
    rw [e] at h2
    have h3 := abs_lt.1 (ha1 j)
    have h4 := abs_le.1 (hmul3 j hia')
    have h5 : |(ki j : ℝ)| ≤ (H : ℝ) + 5 :=
      abs_le.2 ⟨by linarith [h2.1, h3.2, h4.2], by linarith [h2.2, h3.1, h4.1]⟩
    exact_mod_cast h5

/-- **The atom at slot `i`, after inserting the partitions of unity and the equality cutoff.** -/
theorem lattice_split {H : ℕ} {φ : Atom ι} (hs : Supp φ.χ H) {i a b : ℤ} (hab : a ≠ b)
    (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) (x t : ℝ) :
    φ.eval (x + i * t) = φ.c * ∑ k ∈ cube ι H ×ˢ cube ι H, ∑ M ∈ actM φ a b x t,
      amp φ i a b k.1 k.2 (lifts φ a b x t M) * ph3 φ i a b k x t (lifts φ a b x t M) := by
  rw [sum_comm, sum_congr rfl fun M _ => inner_sum hs hab hba hia x t M]
  set V := ep (φ.lam * (x + i * t) ^ 2 + φ.β * (x + i * t)) *
    ∑' n, termU φ.χ φ.C (φ.hv (x + i * t)) n with hV
  have h1 := rho_sum (φ.hv (x + a * t)) (by norm_num : (1 : ℝ) ≤ 2)
  have h2 := rho_sum (φ.hv (x + b * t)) (by norm_num : (1 : ℝ) ≤ 2)
  have h3 := rho_sum (φ.hv t) (by norm_num : (1 : ℝ) ≤ 2)
  have e : ∑ M ∈ actM φ a b x t, rho (φ.hv (x + a * t) - lat M.1) *
      rho (φ.hv (x + b * t) - lat M.2.1) * rho (φ.hv t - lat M.2.2) * V = V := by
    have e1 : ∀ ma ∈ box (φ.hv (x + a * t)) 2,
        ∑ M ∈ box (φ.hv (x + b * t)) 2 ×ˢ box (φ.hv t) 2,
          rho (φ.hv (x + a * t) - lat ma) * rho (φ.hv (x + b * t) - lat M.1) *
            rho (φ.hv t - lat M.2) = rho (φ.hv (x + a * t) - lat ma) := by
      intro ma _
      have e2 : ∀ mb ∈ box (φ.hv (x + b * t)) 2, ∑ m ∈ box (φ.hv t) 2,
          rho (φ.hv (x + a * t) - lat ma) * rho (φ.hv (x + b * t) - lat mb) *
            rho (φ.hv t - lat m) =
          rho (φ.hv (x + a * t) - lat ma) * rho (φ.hv (x + b * t) - lat mb) := by
        intro mb _
        rw [← mul_sum, h3, mul_one]
      refine (sum_product _ _ _).trans ((sum_congr rfl e2).trans ?_)
      rw [← mul_sum, h2, mul_one]
    have e3 : ∑ M ∈ actM φ a b x t, rho (φ.hv (x + a * t) - lat M.1) *
        rho (φ.hv (x + b * t) - lat M.2.1) * rho (φ.hv t - lat M.2.2) = 1 :=
      (sum_product _ _ _).trans ((sum_congr rfl e1).trans h1)
    rw [← sum_mul, e3, one_mul]
  rw [e]
  unfold Atom.eval
  rw [mul_assoc]

end Lattice

/-! ### Lemma 4.5 for one atom -/

section Main

variable {ι : Type*} [Fintype ι]

/-- A triple sum of products. -/
theorem triple_sum {X Y Z : Type*} (A : Finset X) (B : Finset Y) (T : Finset Z) (f : X → ℂ)
    (h : Y → ℂ) (k : Z → ℂ) (C : ℂ) :
    ∑ M ∈ A ×ˢ (B ×ˢ T), C * (f M.1 * (h M.2.1 * k M.2.2)) =
      C * ((∑ x ∈ A, f x) * ((∑ y ∈ B, h y) * ∑ z ∈ T, k z)) := by
  have e1 : ∑ N ∈ B ×ˢ T, h N.1 * k N.2 = (∑ y ∈ B, h y) * ∑ z ∈ T, k z := by
    rw [sum_mul_sum]
    exact sum_product' B T fun y z => h y * k z
  have e2 : ∑ M ∈ A ×ˢ (B ×ˢ T), f M.1 * (h M.2.1 * k M.2.2) =
      (∑ x ∈ A, f x) * ∑ N ∈ B ×ˢ T, h N.1 * k N.2 := by
    rw [sum_mul_sum]
    exact sum_product' A (B ×ˢ T) fun x N => f x * (h N.1 * k N.2)
  rw [← mul_sum, e2, e1]

/-- The product of the three separated factors for the discrete choices `k` and the Fourier
index `ν`. -/
def sepTerm (φ : Atom ι) (i a b : ℤ) (k : (ι → ℤ) × (ι → ℤ))
    (ν : Fin (Fintype.card (T3 ι) + 1) → ℤ) (x t : ℝ) : ℂ :=
  (atomA φ i a b k.1 fun j => ν (emb (inA j))).eval (x + a * t) *
    ((atomB φ i a b k.1 k.2 fun j => ν (emb (inB j))).eval (x + b * t) *
      (atomT φ i a b fun j => ν (emb (inT j))).eval t)

/-- **Lemma 4.5 for one atom.**  The atom at slot `i` is a finite sum over the integral choices
`k ∈ cube²` of absolutely convergent series of products `ψ_a(y_a) ψ_b(y_b) Q(t)`; the coefficient
mass of the dyadic shell `n` is at most `shellK / 2^(nq)`, for every `q`. -/
theorem lemma_4_5_one {g H : ℕ} (hg : 5 ≤ g) {φ : Atom ι} (hφ : Cx g H φ) {i a b : ℤ}
    (hab : a ≠ b) (hba : |b - a| ≤ 3) (hia : |i - a| ≤ 3) :
    ∃ c : (ι → ℤ) × (ι → ℤ) → (Fin (Fintype.card (T3 ι) + 1) → ℤ) → ℂ,
      (∀ k q n, ∑ v : V2367Shell (Fintype.card (T3 ι) + 1) n, ‖c k v.1‖ ≤
        shellK g (ampC (Fintype.card ι) H) (Fintype.card (T3 ι)) q / ((2 : ℝ) ^ n) ^ q) ∧
      (∀ k, Summable fun ν => ‖c k ν‖) ∧
      ∀ x t : ℝ, HasSum (fun ν => φ.c * ∑ k ∈ cube ι H ×ˢ cube ι H,
        c k ν * sepTerm φ i a b k ν x t) (φ.eval (x + i * t)) := by
  choose c h1 h2 h3 using fun k : (ι → ℤ) × (ι → ℤ) => amp_expansion hg hφ hba hia k.1 k.2
  refine ⟨c, h1, h2, fun x t => ?_⟩
  rw [lattice_split hφ.supp hab hba hia x t]
  suffices hk : ∀ k, HasSum (fun ν => c k ν * sepTerm φ i a b k ν x t)
      (∑ M ∈ actM φ a b x t, amp φ i a b k.1 k.2 (lifts φ a b x t M) *
        ph3 φ i a b k x t (lifts φ a b x t M)) from (hasSum_sum fun k _ => hk k).mul_left φ.c
  intro k
  -- for each `k`, sum the expansion over the active lattice points
  have h4 : HasSum (fun ν => ∑ M ∈ actM φ a b x t, c k ν *
      (wave (fun j => ν (emb (inA j))) (resL inA (lifts φ a b x t M)) *
        (wave (fun j => ν (emb (inB j))) (resL inB (lifts φ a b x t M)) *
          wave (fun j => ν (emb (inT j))) (resL inT (lifts φ a b x t M)))) *
        ph3 φ i a b k x t (lifts φ a b x t M))
      (∑ M ∈ actM φ a b x t,
        amp φ i a b k.1 k.2 (lifts φ a b x t M) * ph3 φ i a b k x t (lifts φ a b x t M)) :=
    hasSum_sum fun M _ => (h3 k (lifts φ a b x t M)).mul_right _
  refine h4.congr_fun fun ν => ?_
  -- the lattice sums are independent
  set pA : ι → ℤ := fun j => ν (emb (inA j)) with hpA
  set pB : ι → ℤ := fun j => ν (emb (inB j)) with hpB
  set pT : ι → ℤ := fun j => ν (emb (inT j)) with hpT
  have eA : (atomA φ i a b k.1 pA).eval (x + a * t) = ∑ n ∈ box (φ.hv (x + a * t)) 2,
      wave pA (φ.hv (x + a * t) - lat n) *
        ep (ph (atomA φ i a b k.1 0) (x + a * t) (φ.hv (x + a * t) - lat n)) :=
    eval_sum _ rfl (wave_supp pA) _
  have eB : (atomB φ i a b k.1 k.2 pB).eval (x + b * t) = ∑ n ∈ box (φ.hv (x + b * t)) 2,
      wave pB (φ.hv (x + b * t) - lat n) *
        ep (ph (atomB φ i a b k.1 k.2 0) (x + b * t) (φ.hv (x + b * t) - lat n)) :=
    eval_sum _ rfl (wave_supp pB) _
  have eT : (atomT φ i a b pT).eval t = ∑ n ∈ box (φ.hv t) 2,
      wave pT (φ.hv t - lat n) * ep (ph (atomT φ i a b 0) t (φ.hv t - lat n)) :=
    eval_sum _ rfl (wave_supp pT) _
  show c k ν * ((atomA φ i a b k.1 pA).eval (x + a * t) *
    ((atomB φ i a b k.1 k.2 pB).eval (x + b * t) * (atomT φ i a b pT).eval t)) = _
  rw [eA, eB, eT, ← triple_sum]
  refine sum_congr rfl fun M _ => ?_
  show c k ν * ((wave pA (φ.hv (x + a * t) - lat M.1) *
        ep (ph (atomA φ i a b k.1 0) (x + a * t) (φ.hv (x + a * t) - lat M.1))) *
      ((wave pB (φ.hv (x + b * t) - lat M.2.1) *
          ep (ph (atomB φ i a b k.1 k.2 0) (x + b * t) (φ.hv (x + b * t) - lat M.2.1))) *
        (wave pT (φ.hv t - lat M.2.2) * ep (ph (atomT φ i a b 0) t (φ.hv t - lat M.2.2))))) =
    c k ν * (wave pA (φ.hv (x + a * t) - lat M.1) * (wave pB (φ.hv (x + b * t) - lat M.2.1) *
        wave pT (φ.hv t - lat M.2.2))) *
      (ep (ph (atomA φ i a b k.1 0) (x + a * t) (φ.hv (x + a * t) - lat M.1)) *
        (ep (ph (atomB φ i a b k.1 k.2 0) (x + b * t) (φ.hv (x + b * t) - lat M.2.1)) *
          ep (ph (atomT φ i a b 0) t (φ.hv t - lat M.2.2))))
  ring

end Main

end

end OpenAI086.Manuscript.Chart

#print axioms OpenAI086.Manuscript.Chart.lemma_4_5_one
