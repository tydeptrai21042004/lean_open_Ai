import OpenAI086.Manuscript.Lemma48Interval

/-!
# Lemma 4.8 on all of `L²`: continuity, a.e. invariance, seminorm

The previous files prove the seminorm property of `‖·‖_U` for bounded functions. Lemma 4.10
works in `L²(I)`, so this file extends it by approximation, as the paper does for continuity
("first for bounded functions and then for all `L²` functions by truncation"):

* `gowers8_L2_lipschitz` — `|‖g‖_U⁸ − ‖f‖_U⁸| ≤ 8 ‖g − f‖₂ M⁷` when `‖f‖₂, ‖g‖₂ ≤ M`
  (eight one-vertex replacements, `cube_lipschitz`);
* `gowers8_congr_ae` — `‖·‖_U` depends only on the a.e. class;
* `tendsto_trunc` — truncations `f·1{|f| ≤ n}` converge to `f` in `L²`;
* `unorm_tendsto` — `‖·‖_U` is continuous along `L²`-convergent bounded sequences;
* `unorm_add_L2` — **the triangle inequality for all `L²` functions**;
* `NU`, `N1` — `‖·‖_U` and the `L¹` norm as `Seminorm ℝ (Lp ℂ 2 μ)`, with `N1 ≤ ‖·‖₂`.

These are the seminorms used in the abstract Lemma 4.10 (`Decomposition.decomposition`), with
`E = Lp ℂ 2 μ` and Mathlib's real inner product `⟪f, g⟫ = ∫ Re (conj (f x) · g x)`.
-/

namespace OpenAI086.Manuscript.Cube

open MeasureTheory Finset Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  [MeasurableSub₂ G]

/-! ### Replacing the vertices one at a time -/

/-- The position of a vertex in the order `000, 001, …, 111`. -/
def idx (i j k : Fin 2) : ℕ := 4 * (i : ℕ) + 2 * (j : ℕ) + (k : ℕ)

/-- The vertex in position `n`. -/
def vert (n : ℕ) : Fin 2 × Fin 2 × Fin 2 :=
  (⟨n / 4 % 2, by omega⟩, ⟨n / 2 % 2, by omega⟩, ⟨n % 2, by omega⟩)

theorem vert_iff {n : ℕ} (hn : n < 8) (i j k : Fin 2) : (i, j, k) = vert n ↔ idx i j k = n := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  constructor
  · intro h
    simp only [vert, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk] at h
    obtain ⟨h1, h2, h3⟩ := h
    unfold idx
    omega
  · intro h
    unfold idx at h
    simp only [vert, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
    exact ⟨by omega, by omega, by omega⟩

/-- `g` on the first `n` vertices, `f` on the others. -/
def stage (f g : G → ℂ) (n : ℕ) : Fin 2 → Fin 2 → Fin 2 → G → ℂ :=
  fun i j k => if idx i j k < n then g else f

theorem stage_zero (f g : G → ℂ) : stage f g 0 = fun _ _ _ => f := by
  funext i j k
  simp [stage]

theorem stage_eight (f g : G → ℂ) : stage f g 8 = fun _ _ _ => g := by
  funext i j k
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have h : idx i j k < 8 := by unfold idx; omega
  simp only [stage, if_pos h]

theorem stage_succ (f g : G → ℂ) {n : ℕ} (hn : n < 8) :
    stage f g (n + 1) = upd (stage f g n) (vert n) g := by
  funext i j k
  have hv := vert_iff hn i j k
  simp only [stage, upd]
  split_ifs <;>
    first
    | rfl
    | (exfalso; have := hv.1 ‹_›; omega)
    | (exfalso; have := mt hv.2 ‹_›; omega)

theorem stage_upd (f g : G → ℂ) {n : ℕ} (hn : n < 8) :
    stage f g n = upd (stage f g n) (vert n) f := by
  funext i j k
  have hv := vert_iff hn i j k
  simp only [stage, upd]
  split_ifs <;>
    first
    | rfl
    | (exfalso; have := hv.1 ‹_›; omega)
    | (exfalso; have := mt hv.2 ‹_›; omega)

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The product of the eight `L²` norms after replacing one vertex by `F`. -/
theorem prod_upd_le (G0 : Fin 2 → Fin 2 → Fin 2 → G → ℂ) {M : ℝ≥0∞}
    (hG0 : ∀ i j k, eLpNorm (G0 i j k) 2 μ ≤ M) (ω : Fin 2 × Fin 2 × Fin 2) (F : G → ℂ) :
    ∏ i, ∏ j, ∏ k, eLpNorm (upd G0 ω F i j k) 2 μ ≤ eLpNorm F 2 μ * M ^ 7 := by
  set P : Fin 2 × Fin 2 × Fin 2 → ℝ≥0∞ := fun x => eLpNorm (upd G0 ω F x.1 x.2.1 x.2.2) 2 μ
    with hP
  have e : ∏ x, P x = ∏ i, ∏ j, ∏ k, eLpNorm (upd G0 ω F i j k) 2 μ := by
    simp only [hP, Fintype.prod_prod_type]
  have hPω : P ω = eLpNorm F 2 μ := by
    simp only [hP, upd]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have hrest : ∀ x ∈ univ.erase ω, P x ≤ M := by
    intro x hx
    have hne : (x.1, x.2.1, x.2.2) ≠ ω := (Finset.mem_erase.1 hx).1
    simp only [hP, upd]
    split_ifs with h
    · exact absurd h hne
    · exact hG0 _ _ _
  have hcard : (univ.erase ω).card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ω), Finset.card_univ]
    simp
  rw [← e, ← Finset.mul_prod_erase univ P (Finset.mem_univ ω), hPω]
  refine mul_le_mul' le_rfl ?_
  calc ∏ x ∈ univ.erase ω, P x ≤ M ^ (univ.erase ω).card :=
        Finset.prod_le_pow_card _ _ _ hrest
    _ = M ^ 7 := by rw [hcard]

/-- One vertex replacement. -/
theorem step_bound (G0 : Fin 2 → Fin 2 → Fin 2 → G → ℂ) (hG0m : ∀ i j k, Measurable (G0 i j k))
    {M : ℝ≥0∞} (hM : M < ⊤) (hG0 : ∀ i j k, eLpNorm (G0 i j k) 2 μ ≤ M)
    (ω : Fin 2 × Fin 2 × Fin 2) {f g : G → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfM : eLpNorm f 2 μ ≤ M) (hgM : eLpNorm g 2 μ ≤ M) :
    ‖cubeForm μ (upd G0 ω g) - cubeForm μ (upd G0 ω f)‖ₑ ≤ eLpNorm (g - f) 2 μ * M ^ 7 :=
  (cube_lipschitz μ G0 hG0m (fun i j k => (hG0 i j k).trans_lt hM) ω hg hf (hgM.trans_lt hM)
    (hfM.trans_lt hM)).trans (prod_upd_le μ G0 hG0 ω (g - f))

/-- **Continuity of the cube form in `L²`.** -/
theorem gowers8_L2_lipschitz (f g : G → ℂ) (hf : Measurable f) (hg : Measurable g)
    {M : ℝ≥0∞} (hM : M < ⊤) (hfM : eLpNorm f 2 μ ≤ M) (hgM : eLpNorm g 2 μ ≤ M) :
    ‖gowers8 μ g - gowers8 μ f‖ₑ ≤ 8 * (eLpNorm (g - f) 2 μ * M ^ 7) := by
  have hsm : ∀ n i j k, Measurable (stage f g n i j k) := fun n i j k => by
    unfold stage
    split_ifs
    · exact hg
    · exact hf
  have hsM : ∀ n i j k, eLpNorm (stage f g n i j k) 2 μ ≤ M := fun n i j k => by
    unfold stage
    split_ifs
    · exact hgM
    · exact hfM
  show ‖cubeForm μ (fun _ _ _ => g) - cubeForm μ (fun _ _ _ => f)‖ₑ ≤ _
  rw [← stage_eight f g, ← stage_zero f g,
    ← Finset.sum_range_sub (fun n => cubeForm μ (stage f g n)) 8]
  refine (enorm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.range 8, ‖cubeForm μ (stage f g (n + 1)) - cubeForm μ (stage f g n)‖ₑ
      ≤ ∑ _n ∈ Finset.range 8, eLpNorm (g - f) 2 μ * M ^ 7 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn8 := Finset.mem_range.1 hn
        have h := step_bound μ (stage f g n) (hsm n) hM (hsM n) (vert n) hf hg hfM hgM
        rw [← stage_succ f g hn8, ← stage_upd f g hn8] at h
        exact h
    _ = 8 * (eLpNorm (g - f) 2 μ * M ^ 7) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        norm_num

/-- **`‖·‖_U` depends only on the a.e. class.** -/
theorem gowers8_congr_ae {f g : G → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfin : eLpNorm f 2 μ < ⊤) (hgin : eLpNorm g 2 μ < ⊤) (hfg : f =ᵐ[μ] g) :
    gowers8 μ f = gowers8 μ g := by
  have h := gowers8_L2_lipschitz μ f g hf hg (M := eLpNorm f 2 μ + eLpNorm g 2 μ)
    (ENNReal.add_lt_top.2 ⟨hfin, hgin⟩) le_self_add le_add_self
  have h0 : eLpNorm (g - f) 2 μ = 0 := by
    have hz : g - f =ᵐ[μ] 0 := hfg.mono fun x hx => by
      simp only [Pi.sub_apply, Pi.zero_apply, hx, sub_self]
    rw [eLpNorm_congr_ae hz, eLpNorm_zero]
  rw [h0, zero_mul, mul_zero] at h
  have h1 : ‖gowers8 μ g - gowers8 μ f‖ₑ = 0 := le_antisymm h zero_le
  rw [enorm_eq_zero, sub_eq_zero] at h1
  exact h1.symm

theorem unorm_congr_ae {f g : G → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfin : eLpNorm f 2 μ < ⊤) (hgin : eLpNorm g 2 μ < ⊤) (hfg : f =ᵐ[μ] g) :
    unorm μ f = unorm μ g := by
  unfold unorm
  rw [gowers8_congr_ae μ hf hg hfin hgin hfg]

/-! ### Truncation -/

/-- `f · 1{|f| ≤ n}`. -/
def trunc (n : ℕ) (f : G → ℂ) : G → ℂ := fun x => if ‖f x‖ ≤ n then f x else 0

theorem trunc_measurable {f : G → ℂ} (hf : Measurable f) (n : ℕ) : Measurable (trunc n f) :=
  Measurable.ite (measurableSet_le hf.norm measurable_const) hf measurable_const

theorem trunc_bound (f : G → ℂ) (n : ℕ) (x : G) : ‖trunc n f x‖ ≤ n := by
  unfold trunc
  split_ifs with h
  · exact h
  · simp

theorem trunc_norm_le (f : G → ℂ) (n : ℕ) (x : G) : ‖trunc n f x‖ ≤ ‖f x‖ := by
  unfold trunc
  split_ifs
  · exact le_rfl
  · simp

theorem eLpNorm_trunc_le {f : G → ℂ} (hf : Measurable f) (n : ℕ) :
    eLpNorm (trunc n f) 2 μ ≤ eLpNorm f 2 μ :=
  eLpNorm_mono (trunc_measurable hf n).aestronglyMeasurable (trunc_norm_le f n)

/-- **Truncations converge in `L²`.** -/
theorem tendsto_trunc {f : G → ℂ} (hf : Measurable f) (hfin : eLpNorm f 2 μ < ⊤) :
    Tendsto (fun n : ℕ => eLpNorm (f - trunc n f) 2 μ) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, Measurable (f - trunc n f) := fun n => hf.sub (trunc_measurable hf n)
  have e : ∀ n : ℕ, eLpNorm (f - trunc n f) 2 μ =
      (∫⁻ y, ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := fun n => eLp2 μ (hmeas n)
  have hint : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    intro htop
    have h := eLp2 μ hf
    unfold sq2 at h
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
    rw [h] at hfin
    exact lt_irrefl _ hfin
  have hlim : Tendsto (fun n : ℕ => ∫⁻ y, ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun n y => ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun y => ‖f y‖ₑ ^ (2 : ℝ)) (fun n => (hmeas n).enorm.pow_const _)
      (fun n => ae_of_all _ fun y => by
        show ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ) ≤ ‖f y‖ₑ ^ (2 : ℝ)
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        simp only [Pi.sub_apply, trunc]
        split_ifs
        · simp
        · simp)
      hint
      (ae_of_all _ fun y => by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖f y‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hle : ‖f y‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
        show (0 : ℝ≥0∞) = ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ)
        simp only [Pi.sub_apply, trunc, if_pos hle, sub_self, enorm_zero]
        rw [ENNReal.zero_rpow_of_pos (by norm_num)])
    simpa using h
  rw [show (fun n : ℕ => eLpNorm (f - trunc n f) 2 μ) =
      fun n : ℕ => (∫⁻ y, ‖(f - trunc n f) y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) from funext e]
  have hc := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
  exact hc

/-- **`‖·‖_U` along `L²`-convergent sequences.** -/
theorem unorm_tendsto {F : ℕ → G → ℂ} {f : G → ℂ} (hFm : ∀ n, Measurable (F n))
    (hf : Measurable f) {M : ℝ≥0∞} (hM : M < ⊤) (hFM : ∀ n, eLpNorm (F n) 2 μ ≤ M)
    (hfM : eLpNorm f 2 μ ≤ M) (hconv : Tendsto (fun n => eLpNorm (F n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => unorm μ (F n)) atTop (𝓝 (unorm μ f)) := by
  have hb : ∀ n, ‖gowers8 μ (F n) - gowers8 μ f‖ₑ ≤ 8 * (eLpNorm (F n - f) 2 μ * M ^ 7) :=
    fun n => gowers8_L2_lipschitz μ f (F n) hf (hFm n) hM hfM (hFM n)
  have h0 : Tendsto (fun n => 8 * (eLpNorm (F n - f) 2 μ * M ^ 7)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const hconv (Or.inr (ENNReal.pow_ne_top hM.ne))
    rw [zero_mul] at h1
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (8 : ℝ≥0∞) ≠ ⊤))
    rw [mul_zero] at h2
    exact h2
  have hC : Tendsto (fun n => gowers8 μ (F n)) atTop (𝓝 (gowers8 μ f)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => zero_le) (fun n => ?_)
    rw [edist_eq_enorm_sub]
    exact hb n
  have hE : Tendsto (fun n => ‖gowers8 μ (F n)‖ₑ) atTop (𝓝 ‖gowers8 μ f‖ₑ) :=
    (continuous_enorm.tendsto _).comp hC
  exact ((ENNReal.continuous_rpow_const (y := (1 : ℝ) / 8)).tendsto _).comp hE

/-- **The triangle inequality for `‖·‖_U` on all of `L²`.** -/
theorem unorm_add_L2 {f g : G → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfin : eLpNorm f 2 μ < ⊤) (hgin : eLpNorm g 2 μ < ⊤) :
    unorm μ (f + g) ≤ unorm μ f + unorm μ g := by
  have hc1 : Tendsto (fun n : ℕ => eLpNorm (trunc n f - f) 2 μ) atTop (𝓝 0) :=
    (tendsto_trunc μ hf hfin).congr fun n => eLpNorm_sub_comm _ _ _ _
  have hc2 : Tendsto (fun n : ℕ => eLpNorm (trunc n g - g) 2 μ) atTop (𝓝 0) :=
    (tendsto_trunc μ hg hgin).congr fun n => eLpNorm_sub_comm _ _ _ _
  have hT1 := unorm_tendsto μ (F := fun n => trunc n f) (fun n => trunc_measurable hf n) hf
    hfin (fun n => eLpNorm_trunc_le μ hf n) le_rfl hc1
  have hT2 := unorm_tendsto μ (F := fun n => trunc n g) (fun n => trunc_measurable hg n) hg
    hgin (fun n => eLpNorm_trunc_le μ hg n) le_rfl hc2
  have hMs : eLpNorm f 2 μ + eLpNorm g 2 μ < ⊤ := ENNReal.add_lt_top.2 ⟨hfin, hgin⟩
  have hc3 : Tendsto (fun n : ℕ => eLpNorm ((trunc n f + trunc n g) - (f + g)) 2 μ) atTop
      (𝓝 0) := by
    have hsum := hc1.add hc2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n => zero_le) (fun n => ?_)
    have e : (trunc n f + trunc n g) - (f + g) = (trunc n f - f) + (trunc n g - g) := by
      abel
    rw [e]
    exact eLpNorm_add_le one_le_two
  have hT3 := unorm_tendsto μ (F := fun n => trunc n f + trunc n g)
    (fun n => (trunc_measurable hf n).add (trunc_measurable hg n)) (hf.add hg) hMs
    (fun n => (eLpNorm_add_le one_le_two).trans
      (add_le_add (eLpNorm_trunc_le μ hf n) (eLpNorm_trunc_le μ hg n)))
    (eLpNorm_add_le one_le_two) hc3
  refine le_of_tendsto_of_tendsto' hT3 (hT1.add hT2) fun n => ?_
  exact unorm_add' μ (trunc n f) (trunc n g) (trunc_measurable hf n) (trunc_measurable hg n)
    (Nat.cast_nonneg n) (trunc_bound f n) (trunc_bound g n)

theorem unorm_lt_top {f : G → ℂ} (hf : Measurable f) (hfin : eLpNorm f 2 μ < ⊤) :
    unorm μ f < ⊤ :=
  (unorm_le_eLpNorm μ f hf).trans_lt hfin

/-! ### The two seminorms on `L²` -/

theorem lp_measurable (F : Lp ℂ 2 μ) : Measurable (F : G → ℂ) :=
  (Lp.stronglyMeasurable F).measurable

/-- `‖·‖_U` on `L²`. -/
def NU : Seminorm ℝ (Lp ℂ 2 μ) :=
  Seminorm.of (fun F => (unorm μ (F : G → ℂ)).toReal)
    (fun F H => by
      have hF := lp_measurable μ F
      have hH := lp_measurable μ H
      have hFH := lp_measurable μ (F + H)
      have hsum : eLpNorm ((F : G → ℂ) + H) 2 μ < ⊤ :=
        (eLpNorm_add_le one_le_two).trans_lt
          (ENNReal.add_lt_top.2 ⟨Lp.eLpNorm_lt_top F, Lp.eLpNorm_lt_top H⟩)
      have e : unorm μ ((F + H : Lp ℂ 2 μ) : G → ℂ) = unorm μ ((F : G → ℂ) + H) :=
        unorm_congr_ae μ hFH (hF.add hH) (Lp.eLpNorm_lt_top _) hsum (Lp.coeFn_add F H)
      show (unorm μ ((F + H : Lp ℂ 2 μ) : G → ℂ)).toReal ≤
        (unorm μ (F : G → ℂ)).toReal + (unorm μ (H : G → ℂ)).toReal
      rw [e, ← ENNReal.toReal_add (unorm_lt_top μ hF (Lp.eLpNorm_lt_top F)).ne
        (unorm_lt_top μ hH (Lp.eLpNorm_lt_top H)).ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨unorm_lt_top μ hF (Lp.eLpNorm_lt_top F),
        unorm_lt_top μ hH (Lp.eLpNorm_lt_top H)⟩).ne
        (unorm_add_L2 μ hF hH (Lp.eLpNorm_lt_top F) (Lp.eLpNorm_lt_top H)))
    (fun r F => by
      have hF := lp_measurable μ F
      have hrF := lp_measurable μ (r • F)
      have e1 : ((r • F : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] fun y => (r : ℂ) * F y :=
        (Lp.coeFn_smul r F).mono fun y hy => by rw [hy, Pi.smul_apply, Complex.real_smul]
      have hfin : eLpNorm (fun y => (r : ℂ) * F y) 2 μ < ⊤ := by
        rw [← eLpNorm_congr_ae e1]
        exact Lp.eLpNorm_lt_top _
      show (unorm μ ((r • F : Lp ℂ 2 μ) : G → ℂ)).toReal = ‖r‖ * (unorm μ (F : G → ℂ)).toReal
      rw [unorm_congr_ae μ hrF (measurable_const.mul hF) (Lp.eLpNorm_lt_top _) hfin e1,
        unorm_const_mul, ENNReal.toReal_mul, toReal_enorm, Complex.norm_real])

/-- The normalized `L¹` norm on `L²`. -/
def N1 : Seminorm ℝ (Lp ℂ 2 μ) :=
  Seminorm.of (fun F => (eLpNorm (F : G → ℂ) 1 μ).toReal)
    (fun F H => by
      have hfin : ∀ K : Lp ℂ 2 μ, eLpNorm (K : G → ℂ) 1 μ < ⊤ := fun K =>
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans_lt (Lp.eLpNorm_lt_top K)
      show (eLpNorm ((F + H : Lp ℂ 2 μ) : G → ℂ) 1 μ).toReal ≤
        (eLpNorm (F : G → ℂ) 1 μ).toReal + (eLpNorm (H : G → ℂ) 1 μ).toReal
      rw [eLpNorm_congr_ae (Lp.coeFn_add F H), ← ENNReal.toReal_add (hfin F).ne (hfin H).ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hfin F, hfin H⟩).ne
        (eLpNorm_add_le le_rfl))
    (fun r F => by
      show (eLpNorm ((r • F : Lp ℂ 2 μ) : G → ℂ) 1 μ).toReal =
        ‖r‖ * (eLpNorm (F : G → ℂ) 1 μ).toReal
      rw [eLpNorm_congr_ae (Lp.coeFn_smul r F), eLpNorm_const_smul, ENNReal.toReal_mul,
        toReal_enorm])

/-- `‖·‖_{1,I} ≤ ‖·‖_{2,I}` for normalized measure. -/
theorem N1_le_norm (F : Lp ℂ 2 μ) : N1 μ F ≤ ‖F‖ := by
  show (eLpNorm (F : G → ℂ) 1 μ).toReal ≤ ‖F‖
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

end

end OpenAI086.Manuscript.Cube

#print axioms OpenAI086.Manuscript.Cube.unorm_add_L2
