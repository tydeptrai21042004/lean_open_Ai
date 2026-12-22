import OpenAI086.Native.OuterSmoothCutoffs
import OpenAI086.Native.LocalQ
import OpenAI086.PaperProofs.PaperMixedNormPower
import OpenAI086.Native.OuterNormalization
import OpenAI086.Native.OuterAbsorption

/-! V98: the concrete cutoffs satisfy support, scaled cancellation and
cell assignment with a fixed D=128. Compact support also gives a uniform
bound for the third jet used in dominated convergence. This is not a
Gevrey estimate and does not prove the uniform window bound. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory Filter Set Topology

abbrev v98OmegaJet := outerPartitionJet v97StepJet

theorem v98_omega_support (k : ℕ) (x : ℝ) (hx : 2 < |x|) : v98OmegaJet k x = 0 := by
  apply outer_partition_support v97StepJet v97_step_left v97_step_right
  by_cases h : x ≤ 0
  · exact Or.inl h
  · right
    rw [abs_of_pos (lt_of_not_ge h)] at hx
    exact hx.le

/-- The actual compactly supported third derivative has a global bound.
Unlike the all-order Gevrey requirement, this follows by compactness. -/
theorem v98_phi_third_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |v97PhiJet 3 t| ≤ M := by
  have hc : Continuous (v97PhiJet 3) :=
    ContDiff.continuous_iteratedDeriv 3 (v97_phi_smooth 3) (by rfl)
  have hn : (Icc (-3 : ℝ) 3).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hn hc.abs.continuousOn
  refine ⟨|v97PhiJet 3 t|, abs_nonneg _, ?_⟩
  intro x
  by_cases hx : x ∈ Icc (-3 : ℝ) 3
  · exact hmax hx
  · have hh : 3 ≤ |x| := by
      by_contra! h
      exact hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
    rw [v97_phi_jet_support 3 x hh, abs_zero]
    exact abs_nonneg _

/-- All four marginals cancel for every actual rescaled translate. -/
theorem v98_concrete_scaled_marginals (a : ℝ) (ha : 0 < a) (m : ℤ) :
    HasZeroProgressionMarginals (outerRescaledKernel v98OmegaJet v97PhiJet 128 a m) := by
  exact outer_rescaled_zero_marginals _ _
    (outer_partition_derivative v97StepJet (v97_smooth_jet_derivative v97Step v97_step_smooth))
    (v97_smooth_jet_derivative v97Phi v97_phi_smooth) 128 a 3 ha (by norm_num)
    v97_phi_jet_support m

/-- Fixed-scale three-grid assignment for the concrete W. No abstract
support predicates remain in this assignment. D=128 > 6(2+3·3). -/
theorem v98_concrete_cell (a r0 : ℝ) (ha : 0 < a) (hr : 0 < r0) (n m : ℤ)
    (hscale : outerDyadicScale r0 n = 128*a) :
    ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧ ∃ i : ℤ,
      let L := outerShiftedLattice r0 hr k
      let I : V41Cell := (n,i)
      v41Left L I + L.scale n/3 ≤ a*(m : ℝ) ∧
      a*(m : ℝ) ≤ v41Left L I + 2*L.scale n/3 ∧
      ∀ x t, outerRescaledKernel v98OmegaJet v97PhiJet 128 a m x t ≠ 0 → ∀ j : Fin 4,
        v41Left L I + (1/6 : ℝ)*L.scale n ≤ progressionCoordinate x t j ∧
        progressionCoordinate x t j ≤ v41Left L I + L.scale n - (1/6 : ℝ)*L.scale n := by
  exact outer_assign_kernel_cell v98OmegaJet v97PhiJet 2 3 128 a r0 ha hr n m hscale
    (by norm_num) v98_omega_support (fun k x hx => v97_phi_jet_support k x hx.le)

/-- Concrete convergence of the scale-window forms; no assumed bound on
ψ is needed. This proves convergence, not an L³ estimate for the windows. -/
theorem v98_concrete_window_limit (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : V25S) :
    Tendsto (fun n => outerPairedWindow (v97PhiJet 3) n f a b c) atTop
      (𝓝 ((6 : ℂ) * ∫ x, f x * v25T a b c x)) := by
  obtain ⟨M,_,hM⟩ := v98_phi_third_bounded
  have hc : Continuous (v97PhiJet 3) :=
    ContDiff.continuous_iteratedDeriv 3 (v97_phi_smooth 3) (by rfl)
  have h := outer_paired_window_tendsto (v97PhiJet 3) 3 M hc
    (fun t ht => v97_phi_jet_support 3 t ht.le) hM f hf hb a b c
  simpa [v97_phi_third_at_zero] using h

end OpenAI086.Native
#print axioms OpenAI086.Native.v98_concrete_scaled_marginals
#print axioms OpenAI086.Native.v98_concrete_cell
#print axioms OpenAI086.Native.v98_concrete_window_limit

namespace OpenAI086.Native
open MeasureTheory Filter Set Topology

/-- V99: the concrete window limit now supplies compact testing with
constant C/6. The uniform window estimate remains a premise; in
particular this does not establish Theorem 2.2 or the Gevrey bound. -/
theorem v99_compact_tests_of_concrete_windows (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ (a b c : V24Schwartz) (f : ℝ → ℂ), Measurable f →
      (∀ x, ‖f x‖ ≤ 1) →
      (∃ k : ℕ, ∀ x ∉ Icc (-(k : ℝ)) (k : ℝ), f x = 0) →
      ∀ n, ‖outerPairedWindow (v97PhiJet 3) n f a b c‖ ≤ C *
        ‖v24SchwartzEmbedding a‖ * ‖v24SchwartzEmbedding b‖ * ‖v24SchwartzEmbedding c‖) :
    CompactTestingBound := by
  refine ⟨C/6, by positivity, ?_⟩
  intro a b c f hf hb hk
  have h := le_of_tendsto (v98_concrete_window_limit f hf hb a b c).norm
    (Filter.Eventually.of_forall (hw a b c f hf hb hk))
  rw [norm_mul] at h
  have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [h6] at h
  have h' : ‖∫ x, f x * v25T a b c x‖ ≤
      (C * ‖v24SchwartzEmbedding a‖ * ‖v24SchwartzEmbedding b‖ * ‖v24SchwartzEmbedding c‖)/6 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 6)).2
    simpa [mul_comm] using h
  convert h' using 1 <;> ring

/-- Only the concrete uniform-window estimate is the paper-specific
analytic premise of this final transfer. -/
theorem v99_full_main_of_concrete_windows (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ (a b c : V24Schwartz) (f : ℝ → ℂ), Measurable f →
      (∀ x, ‖f x‖ ≤ 1) →
      (∃ k : ℕ, ∀ x ∉ Icc (-(k : ℝ)) (k : ℝ), f x = 0) →
      ∀ n, ‖outerPairedWindow (v97PhiJet 3) n f a b c‖ ≤ C *
        ‖v24SchwartzEmbedding a‖ * ‖v24SchwartzEmbedding b‖ * ‖v24SchwartzEmbedding c‖) :
    V41FullMainGoal :=
  outer_full_main_of_compact_tests (v99_compact_tests_of_concrete_windows C hC hw)

end OpenAI086.Native
#print axioms OpenAI086.Native.v99_full_main_of_concrete_windows

namespace OpenAI086.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- V100: group a finite sum by its actual image, selecting a maximizing
representative in each fibre. This is a finite summation identity for
actual kernels, not a replacement of the continuous local forms. -/
theorem v100_finite_fibre_bound {A B : Type*} [DecidableEq A] [DecidableEq B] [Nonempty A]
    (F : Finset A) (owner : A → B) (v : A → ℝ≥0∞) (M : ℝ≥0∞)
    (hcard : ∀ b ∈ F.image owner,
      ((F.filter (fun a => owner a = b)).card : ℝ≥0∞) ≤ M) :
    ∃ pick : B → A, (∀ b ∈ F.image owner, pick b ∈ F ∧ owner (pick b) = b) ∧
      (∑ a ∈ F, v a) ≤ M * ∑ b ∈ F.image owner, v (pick b) := by
  classical
  by_cases he : F.Nonempty
  · have hex (b : B) : b ∈ F.image owner → ∃ a ∈ F.filter (fun a => owner a = b),
        ∀ t ∈ F.filter (fun a => owner a = b), v t ≤ v a := by
      intro hb
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
      exact Finset.exists_max_image _ v ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
    let pick : B → A := fun b => if hb : b ∈ F.image owner then
      Classical.choose (hex b hb) else he.choose
    have hp (b : B) (hb : b ∈ F.image owner) :
        pick b ∈ F.filter (fun a => owner a = b) ∧
        ∀ t ∈ F.filter (fun a => owner a = b), v t ≤ v (pick b) := by
      simpa only [pick, dif_pos hb] using Classical.choose_spec (hex b hb)
    refine ⟨pick, fun b hb => Finset.mem_filter.mp (hp b hb).1, ?_⟩
    have hpart : (∑ b ∈ F.image owner, ∑ a ∈ F.filter (fun a => owner a = b), v a) =
        ∑ a ∈ F, v a := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_eq_single (owner a)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hb
        exact (hb (Finset.mem_image_of_mem owner ha)).elim
    rw [← hpart]
    calc
      _ ≤ ∑ b ∈ F.image owner, M * v (pick b) := by
        apply Finset.sum_le_sum
        intro b hb
        calc
          _ ≤ ∑ _a ∈ F.filter (fun a => owner a = b), v (pick b) :=
            Finset.sum_le_sum (hp b hb).2
          _ = ((F.filter (fun a => owner a = b)).card : ℝ≥0∞) * v (pick b) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := _root_.mul_le_mul_left (hcard b hb) _
      _ = _ := by rw [Finset.mul_sum]
  · have hf : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    refine ⟨fun _ => Classical.choice ‹Nonempty A›, ?_, ?_⟩
    · simp [hf]
    · simp [hf]

/-- On a single shifted lattice, the actual finite family of translates
at scales b*2^(-n) pays at most 129 copies of the local bound. The
regularity of each rescaled kernel is still a separate premise. -/
theorem v100_one_grid_translate_bound (L : V41Lattice) (F : Finset (ℤ × ℤ))
    (cell : ℤ × ℤ → V41Cell) (a : ℤ → ℝ) (N : ℕ) (C0 q : ℝ)
    (hq : 2 ≤ q) (f : Fin 4 → ℝ → ℂ) (hf : V41CompactInputs q f)
    (ht : v41MaximalIntegral q f ≠ ⊤)
    (ha : ∀ n, 0 < a n)
    (hdepth : V41DepthRange (F.image cell) N)
    (hscale : ∀ p ∈ F, (cell p).1 = p.1 ∧ L.scale p.1 = 128 * a p.1)
    (hcenter : ∀ p ∈ F, v41Left L (cell p) ≤ a p.1 * (p.2 : ℝ) ∧
       a p.1 * (p.2 : ℝ) ≤ v41Left L (cell p) + L.scale (cell p).1)
    (hadm : ∀ p ∈ F, V41Admissible L (cell p) (1/6) C0
      (outerRescaledKernel v98OmegaJet v97PhiJet 128 (a p.1) p.2)) :
    (∑ p ∈ F, ENNReal.ofReal (L.scale (cell p).1) * ENNReal.ofReal
      ‖fourLinearLocalForm (L.scale (cell p).1)
        (outerRescaledKernel v98OmegaJet v97PhiJet 128 (a p.1) p.2) f‖) ≤
      129 * (v41CN (1/6) C0 q N * v41MaximalIntegral q f) := by
  classical
  let v : ℤ × ℤ → ℝ≥0∞ := fun p => ENNReal.ofReal (L.scale (cell p).1) *
    ENNReal.ofReal ‖fourLinearLocalForm (L.scale (cell p).1)
      (outerRescaledKernel v98OmegaJet v97PhiJet 128 (a p.1) p.2) f‖
  have hcard (I : V41Cell) (hI : I ∈ F.image cell) :
      ((F.filter (fun p => cell p = I)).card : ℝ≥0∞) ≤ 129 := by
    let G := F.filter (fun p => cell p = I)
    have hd (p : ℤ × ℤ) (hp : p ∈ G) : p.1 = I.1 := by
      obtain ⟨hpF, hpI⟩ := Finset.mem_filter.mp hp
      exact (hscale p hpF).1.symm.trans (congrArg Prod.fst hpI)
    have hinj : Set.InjOn Prod.snd (↑G : Set (ℤ × ℤ)) := by
      intro p hp t ht he
      exact Prod.ext ((hd p hp).trans (hd t ht).symm) he
    have hm : ∀ m ∈ G.image Prod.snd, v41Left L I ≤ a I.1 * (m : ℝ) ∧
        a I.1 * (m : ℝ) ≤ v41Left L I + 128 * a I.1 := by
      intro m hm
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hpF,hpI⟩ := Finset.mem_filter.mp hp
      have hh := hcenter p hpF
      rw [hpI, hd p hp] at hh
      have hs := (hscale p hpF).2
      rw [hd p hp] at hs
      simpa only [hs] using hh
    have hb := outer_translate_multiplicity (a I.1) 128 (v41Left L I)
      (ha _) (by norm_num) (G.image Prod.snd) hm
    rw [Finset.card_image_of_injOn hinj] at hb
    have hnat : G.card ≤ 129 := by exact_mod_cast (show (G.card : ℝ) ≤ 129 by linarith)
    exact_mod_cast hnat
  obtain ⟨pick,hpick,hsum⟩ := v100_finite_fibre_bound F cell v 129 hcard
  let w : V41Cell → ℝ → ℝ → ℂ := fun I =>
    outerRescaledKernel v98OmegaJet v97PhiJet 128 (a (pick I).1) (pick I).2
  have hw : ∀ I ∈ F.image cell, V41Admissible L I (1/6) C0 (w I) := by
    intro I hI
    have h := hadm (pick I) (hpick I hI).1
    simpa only [w, (hpick I hI).2] using h
  have he : (∑ I ∈ F.image cell, v (pick I)) = v41LocalSum L (F.image cell) w f := by
    unfold v41LocalSum
    apply Finset.sum_congr rfl
    intro I hI
    simp only [v, w, (hpick I hI).2]
  calc
    _ ≤ 129 * ∑ I ∈ F.image cell, v (pick I) := hsum
    _ = 129 * v41LocalSum L (F.image cell) w f := by rw [he]
    _ ≤ _ := _root_.mul_le_mul_right (CN_spec_finite_native (1/6) C0 q (by norm_num)
      hq N L (F.image cell) w f hdepth hw hf ht) _

/-- Exact length normalization of each translate as it appears in the
scale decomposition. The equality is algebraic; integrability for
interchanging the actual integrals is a separate obligation. -/
theorem v100_translate_local_identity (a : ℝ) (ha : 0 < a) (m : ℤ)
    (f : Fin 4 → ℝ → ℂ) :
    ((128*a : ℝ) : ℂ) * fourLinearLocalForm (128*a)
      (outerRescaledKernel v98OmegaJet v97PhiJet 128 a m) f =
      ∫ x : ℝ, ∫ t : ℝ, (a : ℂ)⁻¹ *
        (outerKernel v98OmegaJet v97PhiJet (x/a-(m : ℝ)) (t/a) : ℂ) *
          ∏ j : Fin 4, f j (progressionCoordinate x t j) := by
  have hr : ((128*a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 128*a ≠ 0 from (show 0 < 128*a by positivity).ne')
  unfold fourLinearLocalForm
  rw [← mul_assoc, pow_two, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [← mul_assoc, outer_rescaled_identity v98OmegaJet v97PhiJet 128 a (128*a)
    (by norm_num) ha rfl m x t]

end OpenAI086.Native
#print axioms OpenAI086.Native.v100_finite_fibre_bound
#print axioms OpenAI086.Native.v100_one_grid_translate_bound
#print axioms OpenAI086.Native.v100_translate_local_identity

namespace OpenAI086.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- V100: all three grids, with a common finite depth window. The
assignment is chosen from the already established middle-third geometry.
The only kernel premise is smoothness and the quantitative derivative
bound at the rescaled length; support and cancellation are derived. -/
theorem v100_three_grid_translate_bound (r0 : ℝ) (hr : 0 < r0)
    (F : Finset (ℤ × ℤ)) (N : ℕ) (d : ℤ) (C0 q : ℝ)
    (hq : 2 ≤ q) (f : Fin 4 → ℝ → ℂ) (hf : V41CompactInputs q f)
    (ht : v41MaximalIntegral q f ≠ ⊤)
    (hdepth : ∀ p ∈ F, d ≤ p.1 ∧ p.1 < d + (N : ℤ))
    (hregular : ∀ n m : ℤ,
      let w := outerRescaledKernel v98OmegaJet v97PhiJet 128 (outerDyadicScale r0 n / 128) m
      (∀ j : ℕ, ContDiff ℝ j (fun z : ℝ × ℝ => w z.1 z.2)) ∧
      (∀ (i j : ℕ) (x t : ℝ), ‖v41Partial i j w x t‖ ≤
        (outerDyadicScale r0 n)⁻¹ ^ (i+j) * Real.rpow
          (C0 * ((i : ℝ) + (j : ℝ) + 2)) (C0 * ((i : ℝ) + (j : ℝ) + 2)))) :
    (∑ p ∈ F, ENNReal.ofReal (outerDyadicScale r0 p.1) * ENNReal.ofReal
      ‖fourLinearLocalForm (outerDyadicScale r0 p.1)
        (outerRescaledKernel v98OmegaJet v97PhiJet 128
          (outerDyadicScale r0 p.1 / 128) p.2) f‖) ≤
      387 * (v41CN (1/6) C0 q N * v41MaximalIntegral q f) := by
  classical
  let a : ℤ → ℝ := fun n => outerDyadicScale r0 n / 128
  have ha (n : ℤ) : 0 < a n := div_pos (outer_dyadic_scale_pos r0 hr n) (by norm_num)
  have hs (n : ℤ) : outerDyadicScale r0 n = 128*a n := by dsimp [a]; ring
  have hex (p : ℤ × ℤ) := v98_concrete_cell (a p.1) r0 (ha _) hr p.1 p.2 (hs _)
  choose k hk i hlo hhi hsupport using hex
  let K : Finset ℤ := {-1, 0, 1}
  have hk' (p : ℤ × ℤ) : k p ∈ K := by
    rcases hk p with h | h | h <;> simp [K,h]
  let cell : ℤ × ℤ → V41Cell := fun p => (p.1,i p)
  let v : ℤ × ℤ → ℝ≥0∞ := fun p => ENNReal.ofReal (outerDyadicScale r0 p.1) *
    ENNReal.ofReal ‖fourLinearLocalForm (outerDyadicScale r0 p.1)
      (outerRescaledKernel v98OmegaJet v97PhiJet 128 (a p.1) p.2) f‖
  have hgrid (g : ℤ) : (∑ p ∈ F.filter (fun p => k p = g), v p) ≤
      129 * (v41CN (1/6) C0 q N * v41MaximalIntegral q f) := by
    let L := outerShiftedLattice r0 hr g
    let G := F.filter (fun p => k p = g)
    have hd : V41DepthRange (G.image cell) N := by
      refine ⟨d,?_⟩
      intro I hI
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hI
      exact hdepth p (Finset.mem_filter.mp hp).1
    have hc : ∀ p ∈ G, v41Left L (cell p) ≤ a p.1 * (p.2 : ℝ) ∧
      a p.1 * (p.2 : ℝ) ≤ v41Left L (cell p) + L.scale (cell p).1 := by
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      have h1 := hlo p
      have h2 := hhi p
      dsimp only at h1 h2
      rw [he] at h1 h2
      have hpos := L.scale_pos p.1
      change v41Left L (cell p) ≤ _ ∧ _ ≤ v41Left L (cell p) + L.scale p.1
      change v41Left L (cell p) + L.scale p.1/3 ≤ _ at h1
      change _ ≤ v41Left L (cell p) + 2*L.scale p.1/3 at h2
      constructor <;> linarith
    have hw : ∀ p ∈ G, V41Admissible L (cell p) (1/6) C0
      (outerRescaledKernel v98OmegaJet v97PhiJet 128 (a p.1) p.2) := by
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      obtain ⟨hsm,hder⟩ := hregular p.1 p.2
      refine ⟨hsm,?_,v98_concrete_scaled_marginals _ (ha _) _,hder⟩
      have h := hsupport p
      dsimp only at h
      rw [he] at h
      exact h
    exact v100_one_grid_translate_bound L G cell a N C0 q hq f hf ht ha hd
      (fun p _ => ⟨rfl,hs _⟩) hc hw
  have hpart : (∑ g ∈ K, ∑ p ∈ F.filter (fun p => k p = g), v p) = ∑ p ∈ F, v p := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    simp [hk' p]
  change (∑ p ∈ F, v p) ≤ _
  rw [← hpart]
  calc
    _ ≤ ∑ g ∈ K, 129 * (v41CN (1/6) C0 q N * v41MaximalIntegral q f) :=
      Finset.sum_le_sum (fun g _ => hgrid g)
    _ = _ := by
      have hK : K.card = 3 := by decide
      rw [Finset.sum_const, nsmul_eq_mul, hK]
      norm_num [mul_assoc]

end OpenAI086.Native
#print axioms OpenAI086.Native.v100_three_grid_translate_bound

namespace OpenAI086.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- V101: absolute sum of the actual rescaled translates at a fixed
continuous scale parameter b, with r0 = 128*b. -/
noncomputable def v101ScaleTranslateMass (F : Finset (ℤ × ℤ))
    (f : Fin 4 → ℝ → ℂ) (b : ℝ) : ℝ≥0∞ :=
  ∑ p ∈ F, ENNReal.ofReal (outerDyadicScale (128*b) p.1) * ENNReal.ofReal
    ‖fourLinearLocalForm (outerDyadicScale (128*b) p.1)
      (outerRescaledKernel v98OmegaJet v97PhiJet 128
        (outerDyadicScale (128*b) p.1 / 128) p.2) f‖

/-- Integration of the finite absolute translate sum against db/b on
[1,2]. The bound uses only b⁻¹ ≤ 1 and the interval's length one, so no
additional dependence on the depth range is introduced. This is the
nonnegative mass bound, not yet the signed window identity or the
compact truncation / maximal-function bridge. -/
theorem v101_integrated_translate_mass
    (F : Finset (ℤ × ℤ)) (N : ℕ) (d : ℤ) (C0 q : ℝ)
    (hq : 2 ≤ q) (f : Fin 4 → ℝ → ℂ) (hf : V41CompactInputs q f)
    (ht : v41MaximalIntegral q f ≠ ⊤)
    (hdepth : ∀ p ∈ F, d ≤ p.1 ∧ p.1 < d + (N : ℤ))
    (hregular : ∀ b : ℝ, b ∈ Icc (1:ℝ) 2 → ∀ n m : ℤ,
      let w := outerRescaledKernel v98OmegaJet v97PhiJet 128 (outerDyadicScale (128*b) n / 128) m
      (∀ j : ℕ, ContDiff ℝ j (fun z : ℝ × ℝ => w z.1 z.2)) ∧
      (∀ (i j : ℕ) (x t : ℝ), ‖v41Partial i j w x t‖ ≤
        (outerDyadicScale (128*b) n)⁻¹ ^ (i+j) * Real.rpow
          (C0 * ((i : ℝ) + (j : ℝ) + 2)) (C0 * ((i : ℝ) + (j : ℝ) + 2)))) :
    (∫⁻ b in Icc (1:ℝ) 2, ENNReal.ofReal (b⁻¹) * v101ScaleTranslateMass F f b) ≤
      387 * (v41CN (1/6) C0 q N * v41MaximalIntegral q f) := by
  let K := 387 * (v41CN (1/6) C0 q N * v41MaximalIntegral q f)
  have hbound : ∀ b ∈ Icc (1:ℝ) 2, ENNReal.ofReal (b⁻¹) * v101ScaleTranslateMass F f b ≤ K := by
    intro b hb
    have hbpos : 0 < b := by linarith [hb.1]
    have hmass : v101ScaleTranslateMass F f b ≤ K :=
      v100_three_grid_translate_bound (128*b) (by positivity) F N d C0 q hq f hf ht hdepth
        (hregular b hb)
    have hinv : b⁻¹ ≤ 1 := by
      have hh : (1:ℝ)/b ≤ 1 := (div_le_iff₀ hbpos).2 (by simpa using hb.1)
      simpa [one_div] using hh
    have hinv' : ENNReal.ofReal (b⁻¹) ≤ 1 := by
      simpa using (ENNReal.ofReal_le_ofReal hinv)
    calc
      _ ≤ 1 * K := mul_le_mul' hinv' hmass
      _ = K := one_mul _
  calc
    _ ≤ ∫⁻ b in Icc (1:ℝ) 2, K := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
      exact hbound b hb
    _ = K := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num

end OpenAI086.Native
#print axioms OpenAI086.Native.v101_integrated_translate_mass

namespace OpenAI086.Native
open MeasureTheory Set
open scoped ENNReal

/-- The maximal function used in the exact local target is bounded by
 the q-root of the nonnegative maximal operator introduced for Lemma 7.1.
This needs no measurable-representative assumption and no maximal theorem. -/
theorem v102_mq_le_maximal_root (q : ℝ) (hq : 0 < q)
    (f : ℝ → ℂ) (x : ℝ) :
    v41Mq q f x ≤ (v101Maximal (outerDensity q f) x)^q⁻¹ := by
  unfold v41Mq
  apply sSup_le
  intro z hz
  obtain ⟨a,b,hab,hax,hxb,rfl⟩ := hz
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hq.le)
  unfold v101Maximal
  apply le_sSup
  exact ⟨a,b,hab,hax,hxb,rfl⟩

/-- Uniform bound of the slot-zero maximal factor for bounded test inputs.
The upper bound is valid for the actual uncentered supremum over all
intervals, including intervals extending outside the support. -/
theorem v102_maximal_bounded (g : ℝ → ℝ≥0∞) (A : ℝ≥0∞)
    (h : ∀ y, g y ≤ A) (x : ℝ) : v101Maximal g x ≤ A := by
  unfold v101Maximal
  apply sSup_le
  intro z hz
  obtain ⟨a,b,hab,hax,hxb,rfl⟩ := hz
  have hlen : 0 < b-a := sub_pos.mpr hab
  calc
    _ ≤ (ENNReal.ofReal (b-a))⁻¹ * ∫⁻ y in Icc a b, A :=
      _root_.mul_le_mul_right (lintegral_mono h) _
    _ = A := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      rw [mul_comm A _, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlen).ne' ENNReal.ofReal_ne_top, one_mul]

end OpenAI086.Native
#print axioms OpenAI086.Native.v102_mq_le_maximal_root
#print axioms OpenAI086.Native.v102_maximal_bounded

namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal

/-- Slot zero in the outer reduction has a uniform L-infinity bound,
without invoking the strong maximal theorem. -/
theorem v102_bounded_mq (q : ℝ) (hq : 0 < q) (f : ℝ → ℂ)
    (A : ℝ≥0∞) (h : ∀ y, ENNReal.ofReal ‖f y‖ ≤ A) (x : ℝ) :
    v41Mq q f x ≤ A := by
  have hd (y : ℝ) : outerDensity q f y ≤ A^q := by
    unfold outerDensity
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
    exact ENNReal.rpow_le_rpow (h y) hq.le
  calc
    _ ≤ (v101Maximal (outerDensity q f) x)^q⁻¹ := v102_mq_le_maximal_root q hq f x
    _ ≤ (A^q)^q⁻¹ := ENNReal.rpow_le_rpow
      (v102_maximal_bounded (outerDensity q f) (A^q) hd x) (inv_nonneg.mpr hq.le)
    _ = A := by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]

/-- The strong L^p power bound required in Section 2, conditional only
on the scalar weighted maximal input at p/q, the constant weight's A_(p/q)
certificate and measurability of the input density. In particular the
choice p=3, 2<q<3 gives the needed exponent. This does not prove the
scalar weighted theorem or the certificate for the constant weight. -/
theorem v102_mq_power_of_scalar_maximal (p q : ℝ) (hq : 0 < q) (hpq : q < p)
    (hscalar : V101ScalarWeightedMaximalInput)
    (hone : V101Ap (p/q) (fun _ => 1)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℂ, Measurable (outerDensity q f) →
      (∫⁻ y, (v41Mq q f y)^p) ≤
        C * ∫⁻ y, ENNReal.ofReal (Real.rpow ‖f y‖ p) := by
  have hp : 0 < p := hq.trans hpq
  have ha : 1 < p/q := (lt_div_iff₀ hq).2 (by simpa using hpq)
  obtain ⟨C,hC,hbound⟩ := hscalar (p/q) ha
  refine ⟨C (v101ApCharacteristic (p/q) (fun _ => 1)), hC _ hone.2.2.2.2, ?_⟩
  intro f hf
  have h := hbound (fun _ => 1) hone (v101Maximal (outerDensity q f))
    (outerDensity q f) ⟨hf,rfl⟩
  simp only [v101WeightedPower, mul_one] at h
  have hqp : q⁻¹*p = p/q := by field_simp
  have hpq' : q*(p/q) = p := by field_simp
  have hd (y : ℝ) : (outerDensity q f y)^(p/q) = ENNReal.ofReal (Real.rpow ‖f y‖ p) := by
    unfold outerDensity
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
      ← ENNReal.rpow_mul, hpq', ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  calc
    _ ≤ ∫⁻ y, ((v101Maximal (outerDensity q f) y)^q⁻¹)^p :=
      lintegral_mono (fun y => ENNReal.rpow_le_rpow (v102_mq_le_maximal_root q hq f y) hp.le)
    _ = ∫⁻ y, (v101Maximal (outerDensity q f) y)^(p/q) := by
      simp_rw [← ENNReal.rpow_mul, hqp]
    _ ≤ _ := by simpa only [hd] using h

end OpenAI086.Native
#print axioms OpenAI086.Native.v102_bounded_mq
#print axioms OpenAI086.Native.v102_mq_power_of_scalar_maximal

/-! V103: exact maximal-function identification, constant weight, and
three-factor Hölder bridge for the outer estimate. Uncompiled candidates.
The scalar weighted maximal theorem is still an explicit dependency. -/
namespace OpenAI086.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The q-root of the maximal operator is exactly the paper's M_q, not
just an upper bound. Monotone inverse powers commute with the supremum. -/
theorem v103_mq_eq_maximal_root (q : ℝ) (hq : 0 < q) (f : ℝ → ℂ) (x : ℝ) :
    v41Mq q f x = (v101Maximal (outerDensity q f) x)^q⁻¹ := by
  apply le_antisymm (v102_mq_le_maximal_root q hq f x)
  have h : v101Maximal (outerDensity q f) x ≤ (v41Mq q f x)^q := by
    unfold v101Maximal
    apply sSup_le
    intro z hz
    obtain ⟨a,b,hab,hax,hxb,rfl⟩ := hz
    let A := v101IntervalAverage (outerDensity q f) a b
    have hA : A^q⁻¹ ≤ v41Mq q f x := by
      unfold v41Mq
      exact le_sSup ⟨a,b,hab,hax,hxb,rfl⟩
    have hp := ENNReal.rpow_le_rpow hA hq.le
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at hp
    exact hp
  have hp := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hq.le)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one] at hp

/-- M_q is measurable without needing a representative of f first. -/
theorem v103_mq_measurable (q : ℝ) (hq : 0 < q) (f : ℝ → ℂ) :
    Measurable (v41Mq q f) := by
  have he : v41Mq q f = fun x => (v101Maximal (outerDensity q f) x)^q⁻¹ :=
    funext (v103_mq_eq_maximal_root q hq f)
  rw [he]
  exact (v103_maximal_measurable (outerDensity q f)).pow_const _

/-- A strong bound conditional on the scalar theorem alone, with the
constant-weight certificate supplied by V103. -/
theorem v103_mq_power (p q : ℝ) (hq : 0 < q) (hpq : q < p)
    (hscalar : V101ScalarWeightedMaximalInput) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℂ, Measurable (outerDensity q f) →
      (∫⁻ y, (v41Mq q f y)^p) ≤ C * ∫⁻ y, outerDensity p f y := by
  exact v102_mq_power_of_scalar_maximal p q hq hpq hscalar
    (v103_one_ap (p/q) ((lt_div_iff₀ hq).2 (by simpa using hpq)))

/-- Three-factor Hölder on the actual real line with extended integrals.
Two ordinary two-factor Hölder applications preserve the exponent 3. -/
theorem v103_holder_three (A B C : ℝ → ℝ≥0∞)
    (ha : Measurable A) (hb : Measurable B) (hc : Measurable C) :
    (∫⁻ x, A x * B x * C x) ≤
      (∫⁻ x, (A x)^ (3:ℝ))^(1/3:ℝ) *
      (∫⁻ x, (B x)^ (3:ℝ))^(1/3:ℝ) *
      (∫⁻ x, (C x)^ (3:ℝ))^(1/3:ℝ) := by
  have h3 : Real.HolderConjugate 3 (3/2) := by
    first | norm_num [Real.holderConjugate_iff] | constructor <;> norm_num | exact?
  have h2 : Real.HolderConjugate 2 2 := by
    first | exact Real.HolderConjugate.two_two | norm_num [Real.holderConjugate_iff] | exact?
  have hbc : (∫⁻ x, (B x * C x)^(3/2:ℝ)) ≤
      (∫⁻ x, (B x)^(3:ℝ))^(1/2:ℝ) * (∫⁻ x, (C x)^(3:ℝ))^(1/2:ℝ) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ) h2
      (hb.pow_const (3/2:ℝ)).aemeasurable (hc.pow_const (3/2:ℝ)).aemeasurable
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (3/2:ℝ)),
      ← ENNReal.rpow_mul, show (3/2:ℝ)*2=3 by norm_num] using h
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ) h3
    ha.aemeasurable (hb.mul hc).aemeasurable
  calc
    _ = ∫⁻ x, A x * (B x * C x) := by simp only [mul_assoc]
    _ ≤ (∫⁻ x, (A x)^(3:ℝ))^(1/3:ℝ) *
      (∫⁻ x, (B x * C x)^(3/2:ℝ))^(2/3:ℝ) := by
        convert h using 1 <;> norm_num [one_div, div_eq_mul_inv]
    _ ≤ (∫⁻ x, (A x)^(3:ℝ))^(1/3:ℝ) *
      ((∫⁻ x, (B x)^(3:ℝ))^(1/2:ℝ) * (∫⁻ x, (C x)^(3:ℝ))^(1/2:ℝ))^(2/3:ℝ) :=
        _root_.mul_le_mul_right (ENNReal.rpow_le_rpow hbc (by norm_num)) _
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (2/3:ℝ))]
      simp only [← ENNReal.rpow_mul, show (1/2:ℝ)*(2/3)=1/3 by norm_num, mul_assoc]

/-- The outer maximal integral is controlled by the three actual cubic
moments and the slot-zero bound. No compact-support hypothesis is used
in this step. -/
theorem v103_maximal_integral_holder (q : ℝ) (hq : 0 < q)
    (f : Fin 4 → ℝ → ℂ) (A : ℝ≥0∞)
    (hA : ∀ y, ENNReal.ofReal ‖f 0 y‖ ≤ A) :
    v41MaximalIntegral q f ≤ A *
      ((∫⁻ x, (v41Mq q (f 1) x)^(3:ℝ))^(1/3:ℝ) *
       (∫⁻ x, (v41Mq q (f 2) x)^(3:ℝ))^(1/3:ℝ) *
       (∫⁻ x, (v41Mq q (f 3) x)^(3:ℝ))^(1/3:ℝ)) := by
  let B := v41Mq q (f 1)
  let C := v41Mq q (f 2)
  let D := v41Mq q (f 3)
  have hb := v103_mq_measurable q hq (f 1)
  have hc := v103_mq_measurable q hq (f 2)
  have hd := v103_mq_measurable q hq (f 3)
  unfold v41MaximalIntegral
  calc
    _ ≤ ∫⁻ x, A * (B x * C x * D x) := by
      apply lintegral_mono
      intro x
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      change v41Mq q (f 0) x * (B x * (C x * D x)) ≤ A * (B x * C x * D x)
      rw [← mul_assoc (B x)]
      exact _root_.mul_le_mul_left (v102_bounded_mq q hq (f 0) A hA) _
    _ = A * ∫⁻ x, B x * C x * D x := lintegral_const_mul _ ((hb.mul hc).mul hd)
    _ ≤ _ := _root_.mul_le_mul_right (v103_holder_three B C D hb hc hd) A

/-- Truncating an input outside any set can only decrease M_q. This
supports the compact truncation step; the local-form equality on the
finite range of scales remains to be supplied. -/
theorem v103_mq_indicator_le (q : ℝ) (hq : 0 < q) (f : ℝ → ℂ)
    (S : Set ℝ) (x : ℝ) : v41Mq q (S.indicator f) x ≤ v41Mq q f x := by
  classical
  rw [v103_mq_eq_maximal_root q hq, v103_mq_eq_maximal_root q hq]
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hq.le)
  apply v101_maximal_mono
  intro y
  by_cases hy : y ∈ S
  · simp [outerDensity, Set.indicator_of_mem hy]
  · simp [outerDensity, Set.indicator_of_notMem hy, Real.zero_rpow hq.ne']

end OpenAI086.Native
#print axioms OpenAI086.Native.v103_mq_eq_maximal_root
#print axioms OpenAI086.Native.v103_mq_power
#print axioms OpenAI086.Native.v103_maximal_integral_holder

/-! V104: a fixed finite spatial window, actual common compact truncation,
and the signed scale integral bound. No Gevrey or scalar maximal theorem
is assumed proved. The dyadic scale-change identity is still open. -/
namespace OpenAI086.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The concrete telescoping identity on *any* sufficiently large integer
window, so the window can be chosen before integrating in x or b. -/
theorem v104_spatial_sum_fixed (X S : ℝ) (m0 : ℤ) (N : ℕ)
    (hl : 1 ≤ X-(m0 : ℝ)) (hr : X-(m0 : ℝ)-(N : ℝ) ≤ 0) :
    (∑ i ∈ Finset.range N, outerKernel v98OmegaJet v97PhiJet
      (X-(m0 : ℝ)-(i : ℝ)) S) = v97PhiJet 4 S := by
  have h := outer_partition_all_jets v97StepJet v97_step_left v97_step_right X m0 N hl hr
  calc
    _ = (∑ i ∈ Finset.range N, v98OmegaJet 0 (X-(m0 : ℝ)-(i : ℝ)))*v97PhiJet 4 S -
      6*(∑ i ∈ Finset.range N, v98OmegaJet 1 (X-(m0 : ℝ)-(i : ℝ)))*v97PhiJet 3 S +
      11*(∑ i ∈ Finset.range N, v98OmegaJet 2 (X-(m0 : ℝ)-(i : ℝ)))*v97PhiJet 2 S -
      6*(∑ i ∈ Finset.range N, v98OmegaJet 3 (X-(m0 : ℝ)-(i : ℝ)))*v97PhiJet 1 S := by
        simp only [outerKernel, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [h 0,h 1,h 2,h 3]; norm_num

/-- Physical scale corresponding to a depth n and b in [1,2]. -/
def v104Scale (b : ℝ) (n : ℤ) : ℝ := outerDyadicScale (128*b) n / 128

theorem v104_scale_eq (b : ℝ) (n : ℤ) :
    v104Scale b n = b*(2:ℝ)^(-n : ℤ) := by
  unfold v104Scale outerDyadicScale
  ring

theorem v104_scale_bounds (b : ℝ) (hb : b ∈ Icc (1:ℝ) 2) (n : ℤ) :
    (2:ℝ)^(-n : ℤ) ≤ v104Scale b n ∧
      v104Scale b n ≤ 2*(2:ℝ)^(-n : ℤ) := by
  rw [v104_scale_eq]
  exact ⟨by simpa using mul_le_mul_of_nonneg_right hb.1
    (show 0 ≤ (2:ℝ)^(-n : ℤ) by positivity),
    mul_le_mul_of_nonneg_right hb.2 (by positivity)⟩

/-- Uniform finite spatial window over all b in [1,2] and x in the
support of the compact test function. Its endpoints are independent of
x, t, and b. This replaces the point-dependent window of V97. -/
theorem v104_uniform_spatial_window (R : ℝ) (hR : 0 ≤ R) (n : ℤ) :
    ∃ M : ℕ, ∀ b ∈ Icc (1:ℝ) 2, ∀ x : ℝ, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel v98OmegaJet v97PhiJet
        (x/v104Scale b n + (M:ℝ) - (i:ℝ)) (t/v104Scale b n)) =
        v97PhiJet 4 (t/v104Scale b n) := by
  let s : ℝ := (2:ℝ)^(-n : ℤ)
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (R/s+2)
  refine ⟨M,?_⟩
  intro b hb x hx t
  have hsa : s ≤ v104Scale b n := (v104_scale_bounds b hb n).1
  have ha : 0 < v104Scale b n := hs.trans_le hsa
  have hX : |x/v104Scale b n| ≤ R/s := by
    rw [abs_div, abs_of_pos ha]
    exact (div_le_div_of_nonneg_right hx ha.le).trans
      (div_le_div_of_nonneg_left hR hs hsa)
  have hl : 1 ≤ x/v104Scale b n - ((-(M:ℤ):ℤ):ℝ) := by
    push_cast
    linarith [(abs_le.mp hX).1]
  have hr : x/v104Scale b n - ((-(M:ℤ):ℤ):ℝ) - ((2*M+1:ℕ):ℝ) ≤ 0 := by
    push_cast
    linarith [(abs_le.mp hX).2]
  have h := v104_spatial_sum_fixed (x/v104Scale b n) (t/v104Scale b n) (-(M:ℤ)) (2*M+1) hl hr
  simpa only [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add] using h

/-- Every finite family of physical scales is bounded uniformly in b.
The sum avoids taking a maximum of a possibly empty family. -/
def v104TruncRadius (F : Finset (ℤ × ℤ)) (R : ℝ) : ℝ :=
  R + 18 * ∑ p ∈ F, (2:ℝ)^(-p.1 : ℤ)

theorem v104_trunc_radius_ge (F : Finset (ℤ × ℤ)) (R : ℝ) :
    R ≤ v104TruncRadius F R := by
  unfold v104TruncRadius
  have h : 0 ≤ ∑ p ∈ F, (2:ℝ)^(-p.1 : ℤ) := Finset.sum_nonneg (fun _ _ => by positivity)
  linarith

/-- The actual integrand is unchanged by simultaneous compact truncation
of all four functions on the finite scale family, if slot zero is already
supported in [-R,R]. The radius follows from |t|≤3a and j≤3. -/
theorem v104_translate_trunc_integrand (F : Finset (ℤ × ℤ)) (R : ℝ) (hR : 0 ≤ R)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ x, R < |x| → f 0 x = 0)
    (p : ℤ × ℤ) (hp : p ∈ F) (b : ℝ) (hb : b ∈ Icc (1:ℝ) 2) (x t : ℝ) :
    let w := outerRescaledKernel v98OmegaJet v97PhiJet 128 (v104Scale b p.1) p.2
    let S := Icc (-v104TruncRadius F R) (v104TruncRadius F R)
    localIntegrand w (fun j => S.indicator (f j)) (x,t) = localIntegrand w f (x,t) := by
  classical
  dsimp only
  let a := v104Scale b p.1
  let w := outerRescaledKernel v98OmegaJet v97PhiJet 128 a p.2
  let K := v104TruncRadius F R
  let S := Icc (-K) K
  change localIntegrand w (fun j => S.indicator (f j)) (x,t) = localIntegrand w f (x,t)
  by_cases hw : w x t = 0
  · simp [localIntegrand,hw]
  by_cases hx : R < |x|
  · have hz : f 0 x = 0 := hf x hx
    have hz' : S.indicator (f 0) x = 0 := by by_cases h : x ∈ S <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,h,hz]
    simp [localIntegrand, Fin.prod_univ_succ, progressionCoordinate,hz,hz']
  have ha : 0 < a := (show 0 < (2:ℝ)^(-p.1 : ℤ) by positivity).trans_le
    (v104_scale_bounds b hb p.1).1
  have hk : outerKernel v98OmegaJet v97PhiJet (x/a-(p.2:ℝ)) (t/a) ≠ 0 := by
    intro hz; apply hw; simp [w,outerRescaledKernel,hz]
  have ht := (outer_kernel_support_box v98OmegaJet v97PhiJet 2 3 _ _ v98_omega_support
    (fun k y hy => v97_phi_jet_support k y hy.le) hk).2
  rw [abs_div,abs_of_pos ha] at ht
  have ht' : |t| ≤ 3*a := (div_le_iff₀ ha).mp ht
  have ha' : a ≤ 2*(2:ℝ)^(-p.1 : ℤ) := (v104_scale_bounds b hb p.1).2
  have hsum : (2:ℝ)^(-p.1 : ℤ) ≤ ∑ z ∈ F, (2:ℝ)^(-z.1 : ℤ) :=
    Finset.single_le_sum (fun z _ => by positivity) hp
  have hcoords (j : Fin 4) : progressionCoordinate x t j ∈ S := by
    have hj : (j.val:ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    have hj0 : 0 ≤ (j.val:ℝ) := by positivity
    have hh : |progressionCoordinate x t j| ≤ K := by
      unfold progressionCoordinate
      calc
        _ ≤ |x| + |(j.val:ℝ)*t| := abs_add_le _ _
        _ = |x| + (j.val:ℝ)*|t| := by rw [abs_mul,abs_of_nonneg hj0]
        _ ≤ R + 3*(3*a) := add_le_add (le_of_not_gt hx)
          (mul_le_mul hj ht' (abs_nonneg _) (by norm_num))
        _ ≤ K := by unfold K v104TruncRadius; linarith
    exact abs_le.mp hh
  unfold localIntegrand
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact Set.indicator_of_mem (hcoords j) _

/-- Exact equality of the original iterated local forms, not merely of a
finite approximation to those forms. -/
theorem v104_translate_trunc_form (F : Finset (ℤ × ℤ)) (R : ℝ) (hR : 0 ≤ R)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ x, R < |x| → f 0 x = 0)
    (p : ℤ × ℤ) (hp : p ∈ F) (b : ℝ) (hb : b ∈ Icc (1:ℝ) 2) :
    let r := outerDyadicScale (128*b) p.1
    let w := outerRescaledKernel v98OmegaJet v97PhiJet 128 (v104Scale b p.1) p.2
    let S := Icc (-v104TruncRadius F R) (v104TruncRadius F R)
    fourLinearLocalForm r w (fun j => S.indicator (f j)) = fourLinearLocalForm r w f := by
  dsimp only
  unfold fourLinearLocalForm
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  apply integral_congr_ae
  filter_upwards [] with t
  exact v104_translate_trunc_integrand F R hR f hf p hp b hb x t

/-- The compactly truncated tuple belongs to the original input class
whenever the four original inputs belong to L^q. -/
theorem v104_compact_inputs (q K : ℝ) (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume) :
    V41CompactInputs q (fun j => (Icc (-K) K).indicator (f j)) := by
  intro j
  constructor
  · change IsCompact (closure (Function.support ((Icc (-K) K).indicator (f j))))
    apply isCompact_Icc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra h
    exact hx (Set.indicator_of_notMem h _)
  · exact (hf j).indicator measurableSet_Icc

/-- The actual signed sum of rescaled forms before the b integration. -/
def v104SignedTranslateSum (F : Finset (ℤ × ℤ)) (f : Fin 4 → ℝ → ℂ) (b : ℝ) : ℂ :=
  ∑ p ∈ F, (outerDyadicScale (128*b) p.1 : ℂ) *
    fourLinearLocalForm (outerDyadicScale (128*b) p.1)
      (outerRescaledKernel v98OmegaJet v97PhiJet 128 (v104Scale b p.1) p.2) f

theorem v104_signed_le_mass (F : Finset (ℤ × ℤ)) (f : Fin 4 → ℝ → ℂ)
    (b : ℝ) (hb : 0 < b) :
    ENNReal.ofReal ‖v104SignedTranslateSum F f b‖ ≤ v101ScaleTranslateMass F f b := by
  unfold v104SignedTranslateSum v101ScaleTranslateMass
  calc
    _ ≤ ENNReal.ofReal (∑ p ∈ F, ‖(outerDyadicScale (128*b) p.1 : ℂ) *
        fourLinearLocalForm (outerDyadicScale (128*b) p.1)
          (outerRescaledKernel v98OmegaJet v97PhiJet 128 (v104Scale b p.1) p.2) f‖) :=
      ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => norm_nonneg _)]
      apply Finset.sum_congr rfl
      intro p _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (outer_dyadic_scale_pos _ (by positivity : 0 < 128*b) p.1),
        ENNReal.ofReal_mul (outer_dyadic_scale_pos _ (by positivity : 0 < 128*b) p.1).le] <;> rfl

/-- Integrating the signed finite translate sum against db/b is controlled
by the V101 mass integral. No unproved cancellation is needed for this
norm bound; identifying this integral with a continuous window still
requires the dyadic change of variables and Fubini. -/
theorem v104_signed_integral_le_mass (F : Finset (ℤ × ℤ)) (f : Fin 4 → ℝ → ℂ) :
    ENNReal.ofReal ‖∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * v104SignedTranslateSum F f b‖ ≤
      ∫⁻ b in Icc (1:ℝ) 2, ENNReal.ofReal (b⁻¹) * v101ScaleTranslateMass F f b := by
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
  have hp : 0 < b := by linarith [hb.1]
  rw [← ofReal_norm, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
  exact _root_.mul_le_mul_right (v104_signed_le_mass F f b hp) _

/-- The actual nonnegative maximal integral decreases under simultaneous
truncation, not just its four individual factors. -/
theorem v104_maximal_integral_trunc (q : ℝ) (hq : 0 < q)
    (f : Fin 4 → ℝ → ℂ) (S : Set ℝ) :
    v41MaximalIntegral q (fun j => S.indicator (f j)) ≤ v41MaximalIntegral q f := by
  unfold v41MaximalIntegral
  apply lintegral_mono
  intro x
  exact Finset.prod_le_prod (fun j _ => v103_mq_indicator_le q hq (f j) S x)

/-- Close the strong-maximal/Hölder assembly with a single finite scalar
constant. The scalar maximal theorem itself is still an explicit input. -/
theorem v104_maximal_integral_cubic (q : ℝ) (hq : 0 < q) (hq3 : q < 3)
    (hscalar : V101ScalarWeightedMaximalInput) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f : Fin 4 → ℝ → ℂ) (A : ℝ≥0∞),
      (∀ y, ENNReal.ofReal ‖f 0 y‖ ≤ A) →
      (∀ j, Measurable (outerDensity q (f j))) →
      v41MaximalIntegral q f ≤ A*C *
        (∫⁻ x, outerDensity 3 (f 1) x)^(1/3:ℝ) *
        (∫⁻ x, outerDensity 3 (f 2) x)^(1/3:ℝ) *
        (∫⁻ x, outerDensity 3 (f 3) x)^(1/3:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := v103_mq_power 3 q hq hq3 hscalar
  let c := C^(1/3:ℝ)
  refine ⟨c*c*c, ?_, ?_⟩
  · have hc : c ≠ ⊤ := by dsimp [c]; exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : 0 < (1/3:ℝ))).2 hC).ne
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hc) hc)
  intro f A hA hf
  have h (j : Fin 4) := ENNReal.rpow_le_rpow (hbound (f j) (hf j)) (by norm_num : 0 ≤ (1/3:ℝ))
  have h' (j : Fin 4) : (∫⁻ x, (v41Mq q (f j) x)^(3:ℝ))^(1/3:ℝ) ≤
      c * (∫⁻ x, outerDensity 3 (f j) x)^(1/3:ℝ) := by
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/3:ℝ)),c] using h j
  calc
    _ ≤ _ := v103_maximal_integral_holder q hq f A hA
    _ ≤ A * ((c * (∫⁻ x, outerDensity 3 (f 1) x)^(1/3:ℝ)) *
      (c * (∫⁻ x, outerDensity 3 (f 2) x)^(1/3:ℝ)) *
      (c * (∫⁻ x, outerDensity 3 (f 3) x)^(1/3:ℝ))) :=
      _root_.mul_le_mul_right (mul_le_mul' (mul_le_mul' (h' 1) (h' 2)) (h' 3)) A
    _ = _ := by ac_rfl

end OpenAI086.Native
#print axioms OpenAI086.Native.v104_uniform_spatial_window
#print axioms OpenAI086.Native.v104_translate_trunc_form
#print axioms OpenAI086.Native.v104_compact_inputs
#print axioms OpenAI086.Native.v104_signed_integral_le_mass
#print axioms OpenAI086.Native.v104_maximal_integral_cubic

namespace OpenAI086.Native
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- All-order regularity remains a mathematical obligation. Naming it
once permits the finite-scale estimate to be used without weakening it. -/
def V104WindowRegular (C0 : ℝ) : Prop :=
  ∀ b : ℝ, b ∈ Icc (1:ℝ) 2 → ∀ n m : ℤ,
    let w := outerRescaledKernel v98OmegaJet v97PhiJet 128 (v104Scale b n) m
    (∀ j : ℕ, ContDiff ℝ j (fun z : ℝ × ℝ => w z.1 z.2)) ∧
    (∀ (i j : ℕ) (x t : ℝ), ‖v41Partial i j w x t‖ ≤
      (outerDyadicScale (128*b) n)⁻¹ ^ (i+j) * Real.rpow
      (C0 * ((i : ℝ) + (j : ℝ) + 2)) (C0 * ((i : ℝ) + (j : ℝ) + 2)))

/-- The uniform finite signed-integral estimate now applies to general
L^q inputs with compact slot zero, without assuming compact support for
slots one through three. The regularity premise is exactly the remaining
Gevrey kernel condition. The signed finite integral is not yet identified
with the paired principal-value scale window. -/
theorem v104_signed_uniform_bound (F : Finset (ℤ × ℤ)) (N : ℕ) (d : ℤ)
    (C0 q : ℝ) (hq : 2 ≤ q) (C : ℝ≥0∞)
    (hC : ∀ n, v41CN (1/6) C0 q n ≤ C)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume)
    (R : ℝ) (hR : 0 ≤ R) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (ht : v41MaximalIntegral q f ≠ ⊤)
    (hdepth : ∀ p ∈ F, d ≤ p.1 ∧ p.1 < d + (N : ℤ))
    (hregular : V104WindowRegular C0) :
    ENNReal.ofReal ‖∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * v104SignedTranslateSum F f b‖ ≤
      387 * (C * v41MaximalIntegral q f) := by
  let K := v104TruncRadius F R
  let S := Icc (-K) K
  let g : Fin 4 → ℝ → ℂ := fun j => S.indicator (f j)
  have hcompact : V41CompactInputs q g := v104_compact_inputs q K f hf
  have hqpos : 0 < q := by linarith
  have hmax : v41MaximalIntegral q g ≤ v41MaximalIntegral q f :=
    v104_maximal_integral_trunc q hqpos f S
  have hfinite : v41MaximalIntegral q g ≠ ⊤ :=
    (lt_of_le_of_lt hmax (lt_top_iff_ne_top.mpr ht)).ne
  have hs (b : ℝ) (hb : b ∈ Icc (1:ℝ) 2) :
      v104SignedTranslateSum F f b = v104SignedTranslateSum F g b := by
    unfold v104SignedTranslateSum
    apply Finset.sum_congr rfl
    intro p hp
    exact congrArg (fun z : ℂ => (outerDyadicScale (128*b) p.1 : ℂ) * z)
      (v104_translate_trunc_form F R hR f hzero p hp b hb).symm
  have he : (∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * v104SignedTranslateSum F f b) =
      ∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * v104SignedTranslateSum F g b := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
    rw [hs b hb]
  rw [he]
  calc
    _ ≤ _ := v104_signed_integral_le_mass F g
    _ ≤ 387 * (v41CN (1/6) C0 q N * v41MaximalIntegral q g) :=
      v101_integrated_translate_mass F N d C0 q hq g hcompact hfinite hdepth hregular
    _ ≤ _ := _root_.mul_le_mul_right (mul_le_mul' (hC N) hmax) _

/-- Exact cubic moment in the normalization of the original Schwartz
embedding. This is the final L³ norm conversion for the outer estimate. -/
theorem v104_schwartz_cubic_norm (f : V24Schwartz) :
    (∫⁻ x, outerDensity 3 (fun y => f y) x)^(1/3:ℝ) =
      ENNReal.ofReal ‖v24SchwartzEmbedding f‖ := by
  rw [v24_L3_ofReal_norm, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (3:ℝ≥0∞) ≠ 0) (by norm_num : (3:ℝ≥0∞) ≠ ⊤)
    f.continuous.aestronglyMeasurable]
  have he (x : ℝ) : outerDensity 3 (fun y => f y) x = ‖f x‖ₑ ^ (3:ℝ) := by
    unfold outerDensity
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : 0 ≤ (3:ℝ)), ofReal_norm]
  simp_rw [he]
  norm_num [one_div]

end OpenAI086.Native
#print axioms OpenAI086.Native.v104_signed_uniform_bound
#print axioms OpenAI086.Native.v104_schwartz_cubic_norm

namespace OpenAI086.Native
open MeasureTheory Set
open scoped BigOperators

/-- Spatial summation inside the actual product-measure integral at one
physical scale. The finite window has already been chosen uniformly in
b by v104_uniform_spatial_window. The remaining premise here is local
integrability, not the spatial identity after integration. -/
theorem v104_fixed_scale_integral (a : ℝ) (ha : 0 < a) (M : ℕ)
    (f : Fin 4 → ℝ → ℂ) (R : ℝ) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hwindow : ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel v98OmegaJet v97PhiJet
        (x/a + (M:ℝ) - (i:ℝ)) (t/a)) = v97PhiJet 4 (t/a))
    (hi : ∀ i ∈ Finset.range (2*M+1), Integrable
      (localIntegrand (outerRescaledKernel v98OmegaJet v97PhiJet 128 a ((i:ℤ)-(M:ℤ))) f)
      (volume : Measure (ℝ × ℝ))) :
    (∑ i ∈ Finset.range (2*M+1), ((128*a:ℝ):ℂ) * fourLinearLocalForm (128*a)
      (outerRescaledKernel v98OmegaJet v97PhiJet 128 a ((i:ℤ)-(M:ℤ))) f) =
      (a:ℂ)⁻¹ * ∫ z : ℝ × ℝ, (v97PhiJet 4 (z.2/a):ℂ) *
        ∏ j : Fin 4, f j (progressionCoordinate z.1 z.2 j) := by
  let G : ℕ → ℝ × ℝ → ℂ := fun i => localIntegrand
    (outerRescaledKernel v98OmegaJet v97PhiJet 128 a ((i:ℤ)-(M:ℤ))) f
  let r : ℂ := ((128*a:ℝ):ℂ)
  have hr : r ≠ 0 := by dsimp [r]; exact_mod_cast (show (128:ℝ)*a ≠ 0 from (show 0 < 128*a by positivity).ne')
  have hac : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpoint (z : ℝ × ℝ) :
      (∑ i ∈ Finset.range (2*M+1), G i z) =
        (128:ℂ)*((v97PhiJet 4 (z.2/a):ℂ) *
          ∏ j : Fin 4, f j (progressionCoordinate z.1 z.2 j)) := by
    by_cases hx : |z.1| ≤ R
    · have hk : (∑ i ∈ Finset.range (2*M+1),
          outerRescaledKernel v98OmegaJet v97PhiJet 128 a ((i:ℤ)-(M:ℤ)) z.1 z.2) =
          (128:ℂ)*(v97PhiJet 4 (z.2/a):ℂ) := by
        have he : (∑ i ∈ Finset.range (2*M+1), (128:ℝ)*outerKernel v98OmegaJet v97PhiJet
            (z.1/a + (M:ℝ) - (i:ℝ)) (z.2/a)) = 128*v97PhiJet 4 (z.2/a) := by
          rw [← Finset.mul_sum, hwindow z.1 hx z.2]
        have hc : (∑ i ∈ Finset.range (2*M+1), (((128:ℝ)*outerKernel v98OmegaJet v97PhiJet
            (z.1/a + (M:ℝ) - (i:ℝ)) (z.2/a):ℝ):ℂ)) =
            (((128:ℝ)*v97PhiJet 4 (z.2/a):ℝ):ℂ) := by exact_mod_cast he
        simpa [outerRescaledKernel, show ∀ i : ℕ, z.1/a-((i:ℝ)-(M:ℝ)) =
          z.1/a+(M:ℝ)-(i:ℝ) by intro i; ring] using hc
      simp only [G,localIntegrand,← Finset.sum_mul]
      rw [hk]
      ring
    · have hz : f 0 z.1 = 0 := hzero z.1 (lt_of_not_ge hx)
      simp [G,localIntegrand,Fin.prod_univ_succ,progressionCoordinate,hz]
  calc
    _ = ∑ i ∈ Finset.range (2*M+1), r⁻¹ * ∫ z, G i z := by
      apply Finset.sum_congr rfl
      intro i hi'
      rw [local_fubini _ _ _ (hi i hi')]
      change r*(r⁻¹^2*(∫ z, G i z)) = _
      field_simp [hr] <;> ring
    _ = r⁻¹ * ∫ z, ∑ i ∈ Finset.range (2*M+1), G i z := by
      rw [Finset.mul_sum, integral_finsetSum _ (fun i hi' => hi i hi')]
    _ = r⁻¹*((128:ℂ)* ∫ z : ℝ × ℝ, (v97PhiJet 4 (z.2/a):ℂ) *
        ∏ j : Fin 4, f j (progressionCoordinate z.1 z.2 j)) := by
      simp_rw [hpoint, integral_const_mul]
    _ = _ := by dsimp [r]; push_cast; field_simp [hac] <;> ring

end OpenAI086.Native
#print axioms OpenAI086.Native.v104_fixed_scale_integral

/-! V105: the derivative-order shifts in the actual four-term differential
kernel, and their exact scaling by a^(-i-j). The quantitative estimates
for both cutoff jets themselves are not assumed to have been proved. -/
namespace OpenAI086.Native
open MeasureTheory Filter Set Topology

/-- Shift the two cutoff jets independently by the two derivative orders. -/
def v105ShiftedKernel (ω φ : ℕ → ℝ → ℝ) (i j : ℕ) (X S : ℝ) : ℝ :=
  outerKernel (fun k => ω (i+k)) (fun k => φ (j+k)) X S

def v105ScaledJet (ω φ : ℕ → ℝ → ℝ) (D a : ℝ) (m : ℤ)
    (i j : ℕ) (x t : ℝ) : ℝ :=
  D * a⁻¹^(i+j) * v105ShiftedKernel ω φ i j (x/a-(m:ℝ)) (t/a)

theorem v105_shifted_deriv_x (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (i j : ℕ) (X S : ℝ) :
    HasDerivAt (fun y => v105ShiftedKernel ω φ i j y S)
      (v105ShiftedKernel ω φ (i+1) j X S) X := by
  let H := fun k l : ℕ => (hω (i+k) X).mul_const (φ (j+l) S)
  convert (((H 0 4).sub ((H 1 3).const_mul 6)).add ((H 2 2).const_mul 11)).sub
      ((H 3 1).const_mul 6) using 1 <;>
    simp [H,v105ShiftedKernel,outerKernel,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> ring

theorem v105_shifted_deriv_t (ω φ : ℕ → ℝ → ℝ)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (i j : ℕ) (X S : ℝ) :
    HasDerivAt (fun y => v105ShiftedKernel ω φ i j X y)
      (v105ShiftedKernel ω φ i (j+1) X S) S := by
  let H := fun k l : ℕ => (hφ (j+l) S).const_mul (ω (i+k) X)
  convert (((H 0 4).sub ((H 1 3).const_mul 6)).add ((H 2 2).const_mul 11)).sub
      ((H 3 1).const_mul 6) using 1 <;>
    simp [H,v105ShiftedKernel,outerKernel,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> ring

theorem v105_scaled_deriv_x (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (D a : ℝ) (m : ℤ) (i j : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => v105ScaledJet ω φ D a m i j y t)
      (v105ScaledJet ω φ D a m (i+1) j x t) x := by
  have hl : HasDerivAt (fun y : ℝ => y/a-(m:ℝ)) a⁻¹ x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const a).sub_const (m:ℝ)
  have h := ((v105_shifted_deriv_x ω φ hω i j (x/a-(m:ℝ)) (t/a)).comp x hl).const_mul
    (D*a⁻¹^(i+j))
  convert h using 1 <;>
    simp [v105ScaledJet,Function.comp_def,show i+1+j=i+j+1 by omega,pow_succ] <;> ring

theorem v105_scaled_deriv_t (ω φ : ℕ → ℝ → ℝ)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (D a : ℝ) (m : ℤ) (i j : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => v105ScaledJet ω φ D a m i j x y)
      (v105ScaledJet ω φ D a m i (j+1) x t) t := by
  have hl : HasDerivAt (fun y : ℝ => y/a) a⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const a
  have h := ((v105_shifted_deriv_t ω φ hφ i j (x/a-(m:ℝ)) (t/a)).comp t hl).const_mul
    (D*a⁻¹^(i+j))
  convert h using 1 <;>
    simp [v105ScaledJet,Function.comp_def,Nat.add_assoc,pow_succ] <;> ring

/-- Move a real derivative to the complex kernel by the continuous
real-linear inclusion. -/
theorem v105_real_complex_deriv (f : ℝ → ℝ) (v x : ℝ)
    (hf : HasDerivAt f v x) : HasDerivAt (fun y => (f y:ℂ)) (v:ℂ) x := by
  simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf

/-- Iterate a genuine complex-valued derivative family. -/
theorem v105_iterated_jets (F : ℕ → ℝ → ℂ)
    (hF : ∀ k x, HasDerivAt (F k) (F (k+1) x) x) (n : ℕ) :
    iteratedDeriv n (F 0) = F n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    exact (hF n x).deriv

/-- Exact mixed partial formula for the original V41 complex kernel.
There is no separate assumption of the mixed derivative identity. -/
theorem v105_rescaled_partial_formula (ω φ : ℕ → ℝ → ℝ)
    (hω : ∀ k x, HasDerivAt (ω k) (ω (k+1) x) x)
    (hφ : ∀ k x, HasDerivAt (φ k) (φ (k+1) x) x)
    (D a : ℝ) (m : ℤ) (i j : ℕ) (x t : ℝ) :
    v41Partial i j (outerRescaledKernel ω φ D a m) x t =
      (v105ScaledJet ω φ D a m i j x t:ℂ) := by
  have hx (s : ℝ) : iteratedDeriv i (fun y => outerRescaledKernel ω φ D a m y s) x =
      (v105ScaledJet ω φ D a m i 0 x s:ℂ) := by
    have h := congrFun (v105_iterated_jets (fun k y => (v105ScaledJet ω φ D a m k 0 y s:ℂ))
      (fun k y => v105_real_complex_deriv _ _ _ (v105_scaled_deriv_x ω φ hω D a m k 0 y s)) i) x
    simpa [v105ScaledJet,v105ShiftedKernel,outerRescaledKernel] using h
  unfold v41Partial
  simp_rw [hx]
  exact congrFun (v105_iterated_jets (fun k y => (v105ScaledJet ω φ D a m i k x y:ℂ))
    (fun k y => v105_real_complex_deriv _ _ _ (v105_scaled_deriv_t ω φ hφ D a m i k x y)) j) t

/-- The exact coefficient sum in W is 24. If each of its eight jet
values is bounded by B, the shifted kernel is bounded by 24 B². -/
theorem v105_shifted_kernel_bound (ω φ : ℕ → ℝ → ℝ) (i j : ℕ) (X S B : ℝ)
    (hB : 0 ≤ B) (hω : ∀ k ≤ 3, |ω (i+k) X| ≤ B)
    (hφ : ∀ k ≤ 4, |φ (j+k) S| ≤ B) :
    |v105ShiftedKernel ω φ i j X S| ≤ 24*B^2 := by
  let p := fun k l : ℕ => ω (i+k) X * φ (j+l) S
  have hp (k l : ℕ) (hk : k ≤ 3) (hl : l ≤ 4) : |p k l| ≤ B^2 := by
    dsimp [p]
    rw [abs_mul,pow_two]
    exact mul_le_mul (hω k hk) (hφ l hl) (abs_nonneg _) hB
  have h0 := hp 0 4 (by decide) (by decide)
  have h1 := hp 1 3 (by decide) (by decide)
  have h2 := hp 2 2 (by decide) (by decide)
  have h3 := hp 3 1 (by decide) (by decide)
  have htri : |p 0 4 - 6*p 1 3 + 11*p 2 2 - 6*p 3 1| ≤
      |p 0 4| + 6*|p 1 3| + 11*|p 2 2| + 6*|p 3 1| := by
    calc
      _ ≤ |p 0 4 - 6*p 1 3 + 11*p 2 2| + |-(6*p 3 1)| := by
        simpa [sub_eq_add_neg] using abs_add_le (p 0 4 - 6*p 1 3 + 11*p 2 2) (-(6*p 3 1))
      _ ≤ (|p 0 4 - 6*p 1 3| + |11*p 2 2|) + |-(6*p 3 1)| :=
        add_le_add_left (abs_add_le _ _) _
      _ ≤ (|p 0 4| + |-(6*p 1 3)| + |11*p 2 2|) + |-(6*p 3 1)| := by
        have h := abs_add_le (p 0 4) (-(6*p 1 3))
        rw [← sub_eq_add_neg] at h
        linarith
      _ = _ := by simp [abs_mul]
  have h : |p 0 4 - 6*p 1 3 + 11*p 2 2 - 6*p 3 1| ≤ 24*B^2 := by linarith
  simpa [p,v105ShiftedKernel,outerKernel] using h

/-- Quantitative mixed-partial estimate for the physical kernel at
r=128a, using only cutoff-jet magnitude bounds at orders i..i+3,
j..j+4. The remaining task is the all-order concrete B choice. -/
theorem v105_concrete_partial_bound (a : ℝ) (ha : 0 < a) (m : ℤ)
    (i j : ℕ) (x t B : ℝ) (hB : 0 ≤ B)
    (hω : ∀ k ≤ 3, |v98OmegaJet (i+k) (x/a-(m:ℝ))| ≤ B)
    (hφ : ∀ k ≤ 4, |v97PhiJet (j+k) (t/a)| ≤ B) :
    ‖v41Partial i j (outerRescaledKernel v98OmegaJet v97PhiJet 128 a m) x t‖ ≤
      (128*a)⁻¹^(i+j) * (3072 * (128:ℝ)^(i+j) * B^2) := by
  rw [v105_rescaled_partial_formula _ _
    (outer_partition_derivative v97StepJet (v97_smooth_jet_derivative v97Step v97_step_smooth))
    (v97_smooth_jet_derivative v97Phi v97_phi_smooth), Complex.norm_real,Real.norm_eq_abs]
  unfold v105ScaledJet
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 128*a⁻¹^(i+j))]
  calc
    _ ≤ (128*a⁻¹^(i+j))*(24*B^2) :=
      mul_le_mul_of_nonneg_left (v105_shifted_kernel_bound _ _ i j _ _ B hB hω hφ) (by positivity)
    _ = _ := by
      rw [mul_inv_rev,mul_pow]
      have h128 : (128:ℝ)⁻¹^(i+j)*(128:ℝ)^(i+j) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        _ = a⁻¹^(i+j)*(3072*B^2) := by ring
        _ = _ := by
          have he : a⁻¹^(i+j)*(3072*B^2) =
              a⁻¹^(i+j)*(3072*B^2)*((128:ℝ)⁻¹^(i+j)*(128:ℝ)^(i+j)) := by rw [h128,mul_one]
          rw [he]; ring

end OpenAI086.Native
#print axioms OpenAI086.Native.v105_rescaled_partial_formula
#print axioms OpenAI086.Native.v105_concrete_partial_bound

/-! V105: the scalar b-to-a identity can be proved by differentiating
its explicit primitive, so no substitution at zero is required. The
remaining Fubini step is the interchange with the full progression form. -/
namespace OpenAI086.Native
open MeasureTheory Set intervalIntegral
open scoped BigOperators

def v105ScaleSlice (ψ' : ℝ → ℝ) (s t b : ℝ) : ℝ :=
  ψ' (t/(b*s))/(b^2*s)

theorem v105_scale_slice_deriv (ψ ψ' : ℝ → ℝ) (s t b : ℝ)
    (hs : 0 < s) (ht : t ≠ 0) (hb : 0 < b)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) :
    HasDerivAt (fun u => -ψ (t/(u*s))/t) (v105ScaleSlice ψ' s t b) b := by
  have ha : b*s ≠ 0 := (mul_pos hb hs).ne'
  have h := (v28_scale_primitive_derivative ψ ψ' t (b*s) ht ha (hψ _)).comp b
    ((hasDerivAt_id b).mul_const s)
  convert h using 1 <;> simp [Function.comp_def,v105ScaleSlice] <;>
    field_simp [hb.ne',hs.ne'] <;> ring

theorem v105_scale_slice_integrable (ψ' : ℝ → ℝ) (hψ : Continuous ψ')
    (s t : ℝ) (hs : 0 < s) :
    IntervalIntegrable (v105ScaleSlice ψ' s t) volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  have hlin : Continuous (fun b : ℝ => b*s) := continuous_id.mul continuous_const
  have hden : Continuous (fun b : ℝ => b^2*s) := (continuous_id.pow 2).mul continuous_const
  have hn (b : ℝ) (hb : b ∈ Icc (1:ℝ) 2) : 0 < b := by linarith [hb.1]
  have harg : ContinuousOn (fun b : ℝ => t/(b*s)) (Icc 1 2) :=
    continuousOn_const.div hlin.continuousOn (fun b hb => (mul_pos (hn b hb) hs).ne')
  exact (hψ.comp_continuousOn harg).div hden.continuousOn
    (fun b hb => (mul_pos (pow_pos (hn b hb) 2) hs).ne')

theorem v105_scale_slice_integral (ψ ψ' : ℝ → ℝ) (s t : ℝ)
    (hs : 0 < s) (ht : t ≠ 0)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hc : Continuous ψ') :
    (∫ b in (1:ℝ)..2, v105ScaleSlice ψ' s t b) =
      (ψ (t/s)-ψ (t/(2*s)))/t := by
  rw [integral_eq_sub_of_hasDerivAt
    (f := fun b => -ψ (t/(b*s))/t)
    (fun b hb => by
      have hb' : b ∈ Icc (1:ℝ) 2 := by simpa [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] using hb
      exact v105_scale_slice_deriv ψ ψ' s t b hs ht (by linarith [hb'.1]) hψ)
    (v105_scale_slice_integrable ψ' hc s t hs)]
  simp only [one_mul]
  ring

theorem v105_dyadic_slice_boundary (n : ℤ) :
    2*(2:ℝ)^(-(n+1):ℤ) = (2:ℝ)^(-n:ℤ) := by
  rw [show -(n+1) = -n+(-1:ℤ) by omega,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  norm_num <;> ring

/-- The finite consecutive depth sum telescopes to the scalar continuous
scale primitive. Endpoints are [2*2^(-(d+N)), 2*2^(-d)]. -/
theorem v105_dyadic_scale_telescope (ψ ψ' : ℝ → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hc : Continuous ψ') (d : ℤ) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∫ b in (1:ℝ)..2,
      v105ScaleSlice ψ' ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) t b) =
      (ψ (t/(2*(2:ℝ)^(-(d+(N:ℤ)):ℤ)))-ψ (t/(2*(2:ℝ)^(-d:ℤ))))/t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,v105_scale_slice_integral ψ ψ' _ t (by positivity) ht hψ hc]
    have he : d+((N+1:ℕ):ℤ) = d+(N:ℤ)+1 := by push_cast; ring
    rw [he,v105_dyadic_slice_boundary]
    ring

/-- Specialization to the concrete temporal jets used by all V104
windows. The scalar identity no longer needs an assumed integrability
or change-of-variables hypothesis. -/
theorem v105_concrete_dyadic_telescope (t : ℝ) (ht : t ≠ 0) (d : ℤ) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∫ b in (1:ℝ)..2,
      v105ScaleSlice (v97PhiJet 4) ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) t b) =
      (v97PhiJet 3 (t/(2*(2:ℝ)^(-(d+(N:ℤ)):ℤ)))-v97PhiJet 3 (t/(2*(2:ℝ)^(-d:ℤ))))/t := by
  apply v105_dyadic_scale_telescope _ _ t ht
  · exact v97_smooth_jet_derivative v97Phi v97_phi_smooth 3
  · exact ContDiff.continuous_iteratedDeriv 4 (v97_phi_smooth 4) (by rfl)

end OpenAI086.Native
#print axioms OpenAI086.Native.v105_concrete_dyadic_telescope

/-! V106: the cutoff hypotheses of the V105 mixed-partial estimate
are now supplied by the explicit derivative budgets, with no presumed
Gevrey jets. The final comparison to the specific rpow envelope in
V104WindowRegular and joint ContDiff assembly are still separate tasks. -/
namespace OpenAI086.Native

/-- The common derivative budget at a fixed total order horizon. -/
def v106KernelJetBudget (N : ℕ) : ℝ := v106OmegaBudget N + v106PhiBudget N

theorem v106_budget_nonneg (N : ℕ) :
    0 ≤ v106OmegaBudget N ∧ 0 ≤ v106PhiBudget N := by
  have hR : 0 ≤ v106RecipBase N := le_trans (le_trans zero_le_one (v106_bump_base_ge N)) (v106_recip_base_ge N)
  constructor
  · unfold v106OmegaBudget; positivity
  · unfold v106PhiBudget v106TransitionBudget; positivity

/-- Actual rescaled partials with an explicit all-order bound on their
magnitudes. The bound grows as exp(O((i+j+1) log(i+j+2))). -/
theorem v106_concrete_partial_explicit (a : ℝ) (ha : 0 < a) (m : ℤ)
    (i j : ℕ) (x t : ℝ) :
    ‖v41Partial i j (outerRescaledKernel v98OmegaJet v97PhiJet 128 a m) x t‖ ≤
      (128*a)⁻¹^(i+j) * (3072*(128:ℝ)^(i+j)*(v106KernelJetBudget (i+j+4))^2) := by
  let N := i+j+4
  have hn := v106_budget_nonneg N
  apply v105_concrete_partial_bound a ha m i j x t (v106KernelJetBudget N)
  · exact add_nonneg hn.1 hn.2
  · intro k hk
    exact (v106_omega_budget N (i+k) (by dsimp [N]; omega) _).trans
      (le_add_of_nonneg_right hn.2)
  · intro k hk
    exact (v106_phi_horizon N (j+k) (by dsimp [N]; omega) _).trans
      (le_add_of_nonneg_left hn.1)

end OpenAI086.Native
#print axioms OpenAI086.Native.v106_concrete_partial_explicit

namespace OpenAI086.Native
open Set

/-- A deliberately generous fixed constant. It is independent of the
physical scale, translate, and all derivative orders. -/
def v106RegularConstant : ℝ := 1000*Real.exp 2

theorem v106_regular_constant_ge : 1000 ≤ v106RegularConstant := by
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  unfold v106RegularConstant
  linarith

/-- Explicit power comparison for the combined cutoff budget, at the
same horizon as the mixed partial. All factors are bounded separately
so there is no asymptotic or order-dependent choice of C0. -/
theorem v106_kernel_budget_envelope (n : ℕ) :
    v106KernelJetBudget (n+4) ≤
      (v106RegularConstant*((n:ℝ)+2))^(10*(n+4)+5) := by
  let N : ℕ := n+4
  let T : ℝ := v106RegularConstant*((n:ℝ)+2)
  let C : ℝ := Real.exp 2
  have hC : 1 ≤ C := Real.one_le_exp_iff.mpr (by norm_num)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hT : 1 ≤ T := by
    dsimp [T]; nlinarith [v106_regular_constant_ge,
      mul_nonneg (sub_nonneg.mpr v106_regular_constant_ge) hn]
  have hTp : 0 ≤ T := le_trans zero_le_one hT
  have hTbig : 2000 ≤ T := by
    dsimp [T]; nlinarith [v106_regular_constant_ge,
      mul_nonneg (sub_nonneg.mpr v106_regular_constant_ge) hn]
  have hC0 : C ≤ v106RegularConstant := by dsimp [v106RegularConstant,C]; linarith
  have hCT : C ≤ T := by
    dsimp [T]; nlinarith [v106_regular_constant_ge,
      mul_nonneg (show 0 ≤ v106RegularConstant by linarith [v106_regular_constant_ge]) hn]
  have hN1 : (N:ℝ)+1 ≤ T := by
    dsimp [N,T]; push_cast
    nlinarith [v106_regular_constant_ge,mul_nonneg (sub_nonneg.mpr v106_regular_constant_ge) hn]
  have hN5 : (N:ℝ)+5 ≤ T := by
    dsimp [N,T]; push_cast
    nlinarith [v106_regular_constant_ge,mul_nonneg (sub_nonneg.mpr v106_regular_constant_ge) hn]
  have hN2 : 2*(N:ℝ)+2 ≤ T := by
    dsimp [N,T]; push_cast
    nlinarith [v106_regular_constant_ge,mul_nonneg (sub_nonneg.mpr v106_regular_constant_ge) hn]
  have hpref : 2*C*((N:ℝ)+1) ≤ T := by
    dsimp [T,N,v106RegularConstant]; push_cast
    nlinarith [mul_nonneg (show 0 ≤ C by linarith) hn,
      mul_nonneg (Real.exp_pos 2).le hn, show C = Real.exp 2 from rfl]
  have hpref' : C*((N:ℝ)+1) ≤ T := by
    have : 0 ≤ C*((N:ℝ)+1) := by positivity
    linarith
  have hB : 2*v106BumpBase N ≤ T^4 := by
    unfold v106BumpBase
    calc
      _ = 4*(2*(N:ℝ)+2)^3 := by ring
      _ ≤ T*T^3 := by
        exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hN2 _) (by positivity) hTp
      _ = _ := by ring
  have hR : v106RecipBase N ≤ T^7 := by
    unfold v106RecipBase
    calc
      _ ≤ T^2*T^4*T := by
        have hN : ((N:ℝ)+1)^2 ≤ T^2 := pow_le_pow_left₀ (by positivity) hN1 _
        exact mul_le_mul (mul_le_mul hN hB (by
          exact mul_nonneg (by norm_num) (le_trans zero_le_one (v106_bump_base_ge N))) (by positivity))
          hCT (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hR0 : 0 ≤ v106RecipBase N := le_trans (le_trans zero_le_one (v106_bump_base_ge N)) (v106_recip_base_ge N)
  have h6R : 6*v106RecipBase N ≤ T^8 := by
    calc
      _ ≤ T*T^7 := mul_le_mul (by linarith) hR hR0 hTp
      _ = _ := by ring
  have h2R : 2*v106RecipBase N ≤ T^8 := by linarith
  have hPow8 : (T^8)^N = T^(8*N) := (pow_mul T 8 N).symm
  have hOmega : v106OmegaBudget N ≤ T^(8*N+1) := by
    unfold v106OmegaBudget
    calc
      _ ≤ T*(T^8)^N := by
        exact mul_le_mul hpref (pow_le_pow_left₀ (by positivity) h6R _) (by positivity) hTp
      _ = _ := by rw [hPow8,pow_succ]; ring
  have hTransition : v106TransitionBudget N ≤ T^(8*N+1) := by
    unfold v106TransitionBudget
    calc
      _ ≤ T*(T^8)^N :=
        mul_le_mul hpref' (pow_le_pow_left₀ (by positivity) h2R _) (by positivity) hTp
      _ = _ := by rw [hPow8,pow_succ]; ring
  have hPhi : v106PhiBudget N ≤ T^(10*N+4) := by
    unfold v106PhiBudget
    calc
      _ ≤ T^N*T^(N+3)*T^(8*N+1) := by
        have hTr0 : 0 ≤ v106TransitionBudget N := by
          unfold v106TransitionBudget
          positivity
        apply mul_le_mul _ hTransition hTr0 (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hN5 _)
          (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity) (by positivity)
      _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega
  have hOm : v106OmegaBudget N ≤ T^(10*N+4) :=
    hOmega.trans (pow_le_pow_right₀ hT (by omega))
  change v106OmegaBudget N + v106PhiBudget N ≤ T^(10*N+5)
  calc
    _ ≤ 2*T^(10*N+4) := by linarith
    _ ≤ T*T^(10*N+4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- The exact paper envelope, with one fixed C0. The arithmetic exponent
21n+91 is bounded by 46(n+2), and C0 is chosen larger than 46. -/
theorem v106_partial_envelope (n : ℕ) :
    3072*(128:ℝ)^n*(v106KernelJetBudget (n+4))^2 ≤
      Real.rpow (v106RegularConstant*((n:ℝ)+2))
        (v106RegularConstant*((n:ℝ)+2)) := by
  let T : ℝ := v106RegularConstant*((n:ℝ)+2)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hC : 1 ≤ Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  have hT : 3072 ≤ T := by
    dsimp [T,v106RegularConstant]
    -- exp(2) >= 3 by exp(x) >= 1+x
    nlinarith [Real.add_one_le_exp 2,mul_nonneg (Real.exp_pos 2).le hn]
  have hT1 : 1 ≤ T := by linarith
  have hp := v106_kernel_budget_envelope n
  change v106KernelJetBudget (n+4) ≤ T^(10*(n+4)+5) at hp
  have hB0 : 0 ≤ v106KernelJetBudget (n+4) :=
    add_nonneg (v106_budget_nonneg _).1 (v106_budget_nonneg _).2
  calc
    _ ≤ T*T^n*(T^(10*(n+4)+5))^2 := by
      exact mul_le_mul (mul_le_mul hT (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        (by positivity) (by positivity)) (pow_le_pow_left₀ hB0 hp 2) (by positivity) (by positivity)
    _ = T^(21*n+91) := by
      calc
        _ = T^1*T^n*(T^(10*(n+4)+5))^2 := by rw [pow_one]
        _ = T^((1+n)+(10*(n+4)+5)*2) := by rw [← pow_mul,← pow_add,← pow_add]
        _ = _ := by congr 1; omega
    _ ≤ T^(46*(n+2)) := pow_le_pow_right₀ hT1 (by omega)
    _ = Real.rpow T ((46*(n+2):ℕ):ℝ) := by rw [Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hT1
      push_cast
      dsimp [T]
      nlinarith [v106_regular_constant_ge,mul_nonneg (sub_nonneg.mpr v106_regular_constant_ge) hn]

/-- Every jet of an all-orders smooth function is again all-orders
smooth. This uses the actual iterated derivative composition law. -/
theorem v106_iterated_jet_add (f : ℝ → ℝ) (k j : ℕ) :
    iteratedDeriv k (iteratedDeriv j f) = iteratedDeriv (k+j) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

theorem v106_smooth_jets (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (j n : ℕ) : ContDiff ℝ n (iteratedDeriv j f) := by
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro m hm
    rw [v106_iterated_jet_add]
    exact ContDiff.continuous_iteratedDeriv _ (hf (m+j)) (by rfl)
  · intro m hm
    rw [v106_iterated_jet_add]
    exact (hf (m+j+1)).differentiable_iteratedDeriv _ (by exact_mod_cast Nat.lt_succ_self (m+j))

/-- Joint smoothness on the two physical coordinates, rather than just
separate partial differentiability. -/
theorem v106_concrete_joint_smooth (a : ℝ) (m : ℤ) (n : ℕ) :
    ContDiff ℝ n (fun z : ℝ × ℝ => outerRescaledKernel v98OmegaJet v97PhiJet 128 a m z.1 z.2) := by
  have hω (j : ℕ) : ContDiff ℝ n (v98OmegaJet j) := by
    change ContDiff ℝ n (fun x => v97StepJet j x-v97StepJet j (x-1))
    have h := v106_smooth_jets v97Step v97_step_smooth j n
    exact h.sub (h.comp (by fun_prop))
  have hφ (j : ℕ) : ContDiff ℝ n (v97PhiJet j) :=
    v106_smooth_jets v97Phi v97_phi_smooth j n
  have hx : ContDiff ℝ n (fun z : ℝ × ℝ => z.1/a-(m:ℝ)) := by fun_prop
  have ht : ContDiff ℝ n (fun z : ℝ × ℝ => z.2/a) := by fun_prop
  have hw (j : ℕ) : ContDiff ℝ n (fun z : ℝ × ℝ => v98OmegaJet j (z.1/a-(m:ℝ))) := (hω j).comp hx
  have hp (j : ℕ) : ContDiff ℝ n (fun z : ℝ × ℝ => v97PhiJet j (z.2/a)) := (hφ j).comp ht
  have h6 : ContDiff ℝ n (fun _ : ℝ × ℝ => (6:ℝ)) := contDiff_const
  have h11 : ContDiff ℝ n (fun _ : ℝ × ℝ => (11:ℝ)) := contDiff_const
  have h128 : ContDiff ℝ n (fun _ : ℝ × ℝ => (128:ℝ)) := contDiff_const
  have hfirst := ((hw 0).mul (hp 4)).sub ((h6.mul (hw 1)).mul (hp 3))
  have hsecond := (hfirst.add ((h11.mul (hw 2)).mul (hp 2))).sub ((h6.mul (hw 3)).mul (hp 1))
  have hreal := h128.mul hsecond
  change ContDiff ℝ n (fun z : ℝ × ℝ => (outerRescaledKernel v98OmegaJet v97PhiJet 128 a m z.1 z.2))
  simpa [outerRescaledKernel,outerKernel,Function.comp_def] using
    (Complex.ofRealCLM.contDiff.comp hreal)

/-- Full source-level candidate for the exact V104 quantitative
regularity premise used by the existing three-lattice estimate. -/
theorem v106_window_regular : V104WindowRegular v106RegularConstant := by
  intro b hb n m
  dsimp
  constructor
  · intro j
    exact v106_concrete_joint_smooth _ _ j
  · intro i j x t
    have hscale : 0 < v104Scale b n :=
      lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^(-n:ℤ)) (v104_scale_bounds b hb n).1
    have h := v106_concrete_partial_explicit (v104Scale b n) hscale m i j x t
    have he : 128*v104Scale b n = outerDyadicScale (128*b) n := by
      rw [v104_scale_eq]
      unfold outerDyadicScale
      ring
    rw [he] at h
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := v106_partial_envelope (i+j)
    push_cast at hh
    exact hh

end OpenAI086.Native
#print axioms OpenAI086.Native.v106_partial_envelope
#print axioms OpenAI086.Native.v106_concrete_joint_smooth
#print axioms OpenAI086.Native.v106_window_regular

namespace OpenAI086.Native
open MeasureTheory Set
open scoped ENNReal

/-- Existence of a fixed regularity constant, at the exact original
kernel and scale normalization. This is a proof candidate, not a build
certificate. -/
theorem v106_exists_window_regular : ∃ C0 : ℝ, 1 ≤ C0 ∧ V104WindowRegular C0 :=
  ⟨v106RegularConstant, by linarith [v106_regular_constant_ge], v106_window_regular⟩

/-- Specialize the V104 finite signed-window estimate to the concrete
regularity constant. The additional hregular parameter is eliminated;
the uniform local estimate hC is still the intended premise. -/
theorem v106_signed_uniform_bound (F : Finset (ℤ × ℤ)) (N : ℕ) (d : ℤ)
    (q : ℝ) (hq : 2 ≤ q) (C : ℝ≥0∞)
    (hC : ∀ n, v41CN (1/6) v106RegularConstant q n ≤ C)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume)
    (R : ℝ) (hR : 0 ≤ R) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (ht : v41MaximalIntegral q f ≠ ⊤)
    (hdepth : ∀ p ∈ F, d ≤ p.1 ∧ p.1 < d + (N : ℤ)) :
    ENNReal.ofReal ‖∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * v104SignedTranslateSum F f b‖ ≤
      387 * (C * v41MaximalIntegral q f) := by
  exact v104_signed_uniform_bound F N d v106RegularConstant q hq C hC f hf R hR hzero ht
    hdepth v106_window_regular

end OpenAI086.Native
#print axioms OpenAI086.Native.v106_exists_window_regular
#print axioms OpenAI086.Native.v106_signed_uniform_bound

/-! V107: the outer maximal bound uses only the unweighted theorem. -/
namespace OpenAI086.Native
open MeasureTheory Set
open scoped ENNReal

/-- Strong M_q power estimate from the actual unweighted scalar theorem. -/
theorem v107_mq_power (p q : ℝ) (hq : 0 < q) (hpq : q < p) (f : ℝ → ℂ)
    (hf : Measurable (outerDensity q f)) :
    (∫⁻ x, (v41Mq q f x)^p) ≤ v107StrongConstant (p/q) * ∫⁻ x, outerDensity p f x := by
  have hp : 0 < p := hq.trans hpq
  have ha : 1 < p/q := (lt_div_iff₀ hq).2 (by simpa using hpq)
  have hqp : q⁻¹*p = p/q := by field_simp
  have hpq' : q*(p/q) = p := by field_simp
  have hd (x : ℝ) : (outerDensity q f x)^(p/q) = outerDensity p f x := by
    unfold outerDensity
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
      ← ENNReal.rpow_mul,hpq',ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  calc
    _ = ∫⁻ x, (v101Maximal (outerDensity q f) x)^(p/q) := by
      simp_rw [v103_mq_eq_maximal_root q hq f,← ENNReal.rpow_mul,hqp]
    _ ≤ _ := by
      simpa only [hd] using v107_strong_unweighted (p/q) ha (outerDensity q f) hf

/-- The cubic maximal integral in Lemma 2.4, without the weighted
maximal theorem or the extrapolation theorem as hypotheses. -/
theorem v107_maximal_integral_cubic (q : ℝ) (hq : 0 < q) (hq3 : q < 3)
    (f : Fin 4 → ℝ → ℂ) (A : ℝ≥0∞)
    (hA : ∀ y, ENNReal.ofReal ‖f 0 y‖ ≤ A)
    (hf : ∀ j, Measurable (outerDensity q (f j))) :
    v41MaximalIntegral q f ≤ A*(v107StrongConstant (3/q)) *
      (∫⁻ x, outerDensity 3 (f 1) x)^(1/3:ℝ) *
      (∫⁻ x, outerDensity 3 (f 2) x)^(1/3:ℝ) *
      (∫⁻ x, outerDensity 3 (f 3) x)^(1/3:ℝ) := by
  let C := v107StrongConstant (3/q)
  let c := C^(1/3:ℝ)
  have h (j : Fin 4) := ENNReal.rpow_le_rpow (v107_mq_power 3 q hq hq3 (f j) (hf j))
    (by norm_num : 0 ≤ (1/3:ℝ))
  have h' (j : Fin 4) : (∫⁻ x, (v41Mq q (f j) x)^(3:ℝ))^(1/3:ℝ) ≤
      c * (∫⁻ x, outerDensity 3 (f j) x)^(1/3:ℝ) := by
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/3:ℝ)),c,C] using h j
  have hc : c*c*c = C := by
    dsimp [c]
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0 ≤ (1/3:ℝ)) (by norm_num : 0 ≤ (1/3:ℝ)),
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0 ≤ (1/3:ℝ)+(1/3:ℝ)) (by norm_num : 0 ≤ (1/3:ℝ))]
    norm_num
  calc
    _ ≤ _ := v103_maximal_integral_holder q hq f A hA
    _ ≤ A * ((c * (∫⁻ x, outerDensity 3 (f 1) x)^(1/3:ℝ)) *
      (c * (∫⁻ x, outerDensity 3 (f 2) x)^(1/3:ℝ)) *
      (c * (∫⁻ x, outerDensity 3 (f 3) x)^(1/3:ℝ))) :=
      _root_.mul_le_mul_right (mul_le_mul' (mul_le_mul' (h' 1) (h' 2)) (h' 3)) A
    _ = _ := by
      change _ = A*C * _ * _ * _
      rw [← hc]
      ac_rfl

/-- All scalar maximal and Gevrey inputs to the finite signed-window
bound are supplied by V106–107. The uniform C_N estimate remains the
intended paper premise, and full dyadic-to-continuous Fubini remains open. -/
theorem v107_signed_cubic_bound (F : Finset (ℤ × ℤ)) (N : ℕ) (d : ℤ)
    (q : ℝ) (hq : 2 ≤ q) (hq3 : q < 3) (C : ℝ≥0∞)
    (hC : ∀ n, v41CN (1/6) v106RegularConstant q n ≤ C)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume)
    (hm : ∀ j, Measurable (outerDensity q (f j)))
    (R : ℝ) (hR : 0 ≤ R) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (A : ℝ≥0∞) (hA : A ≠ ⊤) (hbound : ∀ y, ENNReal.ofReal ‖f 0 y‖ ≤ A)
    (h3 : ∀ j : Fin 4, (∫⁻ x, outerDensity 3 (f j) x) ≠ ⊤)
    (hdepth : ∀ p ∈ F, d ≤ p.1 ∧ p.1 < d + (N : ℤ)) :
    ENNReal.ofReal ‖∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ * v104SignedTranslateSum F f b‖ ≤
      387 * (C * (A*(v107StrongConstant (3/q)) *
        (∫⁻ x, outerDensity 3 (f 1) x)^(1/3:ℝ) *
        (∫⁻ x, outerDensity 3 (f 2) x)^(1/3:ℝ) *
        (∫⁻ x, outerDensity 3 (f 3) x)^(1/3:ℝ))) := by
  have hq0 : 0 < q := by linarith
  have hb := v107_maximal_integral_cubic q hq0 hq3 f A hbound hm
  have hc := (v107_strong_constant_finite (3/q) ((lt_div_iff₀ hq0).2 (by simpa using hq3))).ne
  have hr (j : Fin 4) : ((∫⁻ x, outerDensity 3 (f j) x)^(1/3:ℝ)) ≠ ⊤ :=
    ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : 0 < (1/3:ℝ))).2 (lt_top_iff_ne_top.mpr (h3 j))).ne
  have ht : v41MaximalIntegral q f ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hb
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hA hc) (hr 1)) (hr 2)) (hr 3))))
  exact (v106_signed_uniform_bound F N d q hq C hC f hf R hR hzero ht hdepth).trans
    (_root_.mul_le_mul_right (_root_.mul_le_mul_right hb C) 387)

end OpenAI086.Native

/-! V108: finite continuous reconstruction for the actual progression
integrand (paper Lemma 2.4, pp. 5–6). Bounded measurable test data are
used here; this includes compact bounded slot zero and Schwartz slots
1–3. These are source candidates, not kernel-verified declarations. -/
namespace OpenAI086.Native
open MeasureTheory Set Filter intervalIntegral
open scoped BigOperators

/-- A bounded measurable function supported on a compact set is integrable.
This explicit lemma prevents using totalized Bochner integrals as Fubini
certificates. -/
theorem v108_integrable_compact_bound {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (K : Set X) (hK : IsCompact K) (G : X → ℂ) (hm : Measurable G)
    (B : ℝ) (hb : ∀ z ∈ K, ‖G z‖ ≤ B)
    (hz : ∀ z ∉ K, G z = 0) : Integrable G μ := by
  have hi : IntegrableOn G K μ := by
    apply IntegrableOn.of_bound hK.measure_lt_top hm.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem hK.measurableSet] with z h
    exact hb z h
  exact hi.integrable_of_forall_notMem_eq_zero hz

/-- The four-input product in the exact progression coordinates. -/
def v108Progression (f : Fin 4 → ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∏ j : Fin 4, f j (progressionCoordinate z.1 z.2 j)

theorem v108_progression_measurable (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ j, Measurable (f j)) : Measurable (v108Progression f) := by
  unfold v108Progression
  apply Finset.measurable_prod _
  intro j _
  apply (hf j).comp
  unfold progressionCoordinate
  fun_prop

theorem v108_progression_bound (f : Fin 4 → ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j x, ‖f j x‖ ≤ B) (z : ℝ × ℝ) : ‖v108Progression f z‖ ≤ B^4 := by
  rw [v108Progression, norm_prod]
  calc
    _ ≤ ∏ _j : Fin 4, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb j _)
    _ = _ := by simp

theorem v108_progression_zero (f : Fin 4 → ℝ → ℂ) (z : ℝ × ℝ)
    (h : f 0 z.1 = 0) : v108Progression f z = 0 := by
  simp [v108Progression, Fin.prod_univ_succ, progressionCoordinate, h]

/-- Local kernel support in the t variable, independent of translate. -/
theorem v108_kernel_time_zero (a : ℝ) (ha : 0 < a) (m : ℤ) (x t : ℝ)
    (ht : 3*a < |t|) : outerRescaledKernel v98OmegaJet v97PhiJet 128 a m x t = 0 := by
  have h : 3 ≤ |t/a| := by
    rw [abs_div, abs_of_pos ha]
    exact (le_div_iff₀ ha).2 (le_of_lt ht)
  have hz (k : ℕ) : v97PhiJet k (t/a) = 0 := v97_phi_jet_support k _ h
  simp [outerRescaledKernel, outerKernel, hz]

/-- The local Fubini premise of V104 is now supplied by compact support
and bounded measurable data, not by an extra integrability assumption. -/
theorem v108_local_integrable (a : ℝ) (ha : 0 < a) (m : ℤ)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0) :
    Integrable (localIntegrand (outerRescaledKernel v98OmegaJet v97PhiJet 128 a m) f)
      (volume : Measure (ℝ × ℝ)) := by
  let K := Icc (-R) R ×ˢ Icc (-(3*a)) (3*a)
  let w := outerRescaledKernel v98OmegaJet v97PhiJet 128 a m
  have hw : Continuous (fun z : ℝ × ℝ => w z.1 z.2) :=
    (v106_concrete_joint_smooth a m 0).continuous
  have hm : Measurable (localIntegrand w f) := hw.measurable.mul (v108_progression_measurable f hf)
  refine v108_integrable_compact_bound volume K (isCompact_Icc.prod isCompact_Icc)
    _ hm (3072*(v106KernelJetBudget 4)^2*B^4) ?_ ?_
  · intro z _
    have hk : ‖w z.1 z.2‖ ≤ 3072*(v106KernelJetBudget 4)^2 := by
      simpa [w, v41Partial] using v106_concrete_partial_explicit a ha m 0 0 z.1 z.2
    change ‖w z.1 z.2 * v108Progression f z‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hk (v108_progression_bound f B hB hb z) (norm_nonneg _) (by positivity)
  · intro z hz
    by_cases hx : |z.1| ≤ R
    · have ht : 3*a < |z.2| := by
        by_contra! ht
        exact hz ⟨abs_le.mp hx,abs_le.mp ht⟩
      simp [localIntegrand,w,v108_kernel_time_zero a ha m z.1 z.2 ht]
    · change w z.1 z.2 * v108Progression f z = 0
      rw [v108_progression_zero f z (hzero _ (lt_of_not_ge hx)),mul_zero]

/-- The existing exact fixed-scale identity with its integrability
obligation discharged for the paper's test class. -/
theorem v108_fixed_scale_integral (a : ℝ) (ha : 0 < a) (M : ℕ)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hwindow : ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel v98OmegaJet v97PhiJet
        (x/a + (M:ℝ) - (i:ℝ)) (t/a)) = v97PhiJet 4 (t/a)) :
    (∑ i ∈ Finset.range (2*M+1), ((128*a:ℝ):ℂ) * fourLinearLocalForm (128*a)
      (outerRescaledKernel v98OmegaJet v97PhiJet 128 a ((i:ℤ)-(M:ℤ))) f) =
      (a:ℂ)⁻¹ * ∫ z : ℝ × ℝ, (v97PhiJet 4 (z.2/a):ℂ) * v108Progression f z := by
  exact v104_fixed_scale_integral a ha M f R hzero hwindow
    (fun i _ => v108_local_integrable a ha _ f hf B R hB hb hzero)

/-- The actual b-slice, extended by zero off the scale interval.
The b^(-2) factor is exactly db/b times the physical a^(-1). -/
def v108ScaleDensity (s : ℝ) (f : Fin 4 → ℝ → ℂ)
    (p : ℝ × (ℝ × ℝ)) : ℂ :=
  (Icc (1:ℝ) 2).indicator (fun b =>
    (v105ScaleSlice (v97PhiJet 4) s p.2.2 b : ℂ) * v108Progression f p.2) p.1

/-- Compact support and an explicit uniform bound on the joint (b,x,t)
integrand. In particular the scale integral can be interchanged with
both spatial variables without an assumed Fubini certificate. -/
theorem v108_joint_scale_integrable (s : ℝ) (hs : 0 < s)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0) :
    Integrable (v108ScaleDensity s f) (volume : Measure (ℝ × (ℝ × ℝ))) := by
  let K := Icc (1:ℝ) 2 ×ˢ (Icc (-R) R ×ˢ Icc (-(6*s)) (6*s))
  have hφ : Continuous (v97PhiJet 4) :=
    ContDiff.continuous_iteratedDeriv 4 (v97_phi_smooth 4) (by rfl)
  have hslice : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      (v105ScaleSlice (v97PhiJet 4) s p.2.2 p.1 : ℂ) * v108Progression f p.2) := by
    apply Measurable.mul _ ((v108_progression_measurable f hf).comp measurable_snd)
    unfold v105ScaleSlice
    fun_prop
  have he : v108ScaleDensity s f = (Prod.fst ⁻¹' Icc (1:ℝ) 2).indicator
      (fun p : ℝ × (ℝ × ℝ) =>
        (v105ScaleSlice (v97PhiJet 4) s p.2.2 p.1 : ℂ) * v108Progression f p.2) := by
    funext p
    by_cases hp : p.1 ∈ Icc (1:ℝ) 2 <;> simp [v108ScaleDensity,hp]
  have hm : Measurable (v108ScaleDensity s f) := by
    rw [he]
    exact hslice.indicator (measurable_fst measurableSet_Icc)
  refine v108_integrable_compact_bound volume K (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    _ hm ((v106PhiBudget 4 / s)*B^4) ?_ ?_
  · intro p hp
    have hbp : 0 < p.1 := lt_of_lt_of_le (by norm_num) hp.1.1
    have hsq : 1 ≤ p.1^2 := by nlinarith [hp.1.1, sq_nonneg (p.1-1)]
    have hd : s ≤ p.1^2*s := by
      simpa using mul_le_mul_of_nonneg_right hsq hs.le
    have hpos : 0 < p.1^2*s := hs.trans_le hd
    have hphi : |v97PhiJet 4 (p.2.2/(p.1*s))| ≤ v106PhiBudget 4 := v106_phi_horizon 4 4 le_rfl _
    have hbudget : 0 ≤ v106PhiBudget 4 := (abs_nonneg _).trans hphi
    have hsl : |v105ScaleSlice (v97PhiJet 4) s p.2.2 p.1| ≤ v106PhiBudget 4 / s := by
      unfold v105ScaleSlice
      rw [abs_div,abs_of_pos hpos]
      exact (div_le_div_of_nonneg_right hphi hpos.le).trans (div_le_div_of_nonneg_left hbudget hs hd)
    rw [v108ScaleDensity,indicator_of_mem hp.1,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hsl (v108_progression_bound f B hB hb _) (norm_nonneg _) (div_nonneg hbudget hs.le)
  · intro p hp
    by_cases hscale : p.1 ∈ Icc (1:ℝ) 2
    · rw [v108ScaleDensity,indicator_of_mem hscale]
      by_cases hx : |p.2.1| ≤ R
      · have ht : 6*s < |p.2.2| := by
          by_contra! ht
          exact hp ⟨hscale,abs_le.mp hx,abs_le.mp ht⟩
        have hpos : 0 < p.1*s := mul_pos (by linarith [hscale.1]) hs
        have hbig : 3 ≤ |p.2.2/(p.1*s)| := by
          rw [abs_div,abs_of_pos hpos]
          apply (le_div_iff₀ hpos).2
          have hh := mul_le_mul_of_nonneg_right hscale.2 hs.le
          linarith
        simp [v105ScaleSlice,v97_phi_jet_support 4 _ hbig]
      · rw [v108_progression_zero f p.2 (hzero _ (lt_of_not_ge hx)),mul_zero]
    · simp [v108ScaleDensity,hscale]

/-- Exact swap of the scale parameter and the two-dimensional Lebesgue
integral. All integrability hypotheses are constructed above. -/
theorem v108_scale_fubini (s : ℝ) (hs : 0 < s)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0) :
    (∫ b in Icc (1:ℝ) 2, ∫ z : ℝ × ℝ,
      (v105ScaleSlice (v97PhiJet 4) s z.2 b : ℂ) * v108Progression f z) =
    ∫ z : ℝ × ℝ, ∫ b in Icc (1:ℝ) 2,
      (v105ScaleSlice (v97PhiJet 4) s z.2 b : ℂ) * v108Progression f z := by
  have hi := v108_joint_scale_integrable s hs f hf B R hB hb hzero
  rw [Measure.volume_eq_prod] at hi
  have h := integral_integral_swap (f := fun b z => v108ScaleDensity s f (b,z)) hi
  have hl (b : ℝ) : (∫ z : ℝ × ℝ, v108ScaleDensity s f (b,z)) =
      (Icc (1:ℝ) 2).indicator (fun b => ∫ z : ℝ × ℝ,
        (v105ScaleSlice (v97PhiJet 4) s z.2 b : ℂ) * v108Progression f z) b := by
    by_cases hb' : b ∈ Icc (1:ℝ) 2 <;> simp [v108ScaleDensity,hb']
  simp_rw [hl,integral_indicator measurableSet_Icc] at h
  simpa only [v108ScaleDensity,integral_indicator measurableSet_Icc] using h

/-- Exact algebraic conversion of db/b times a^(-1) to the density
used in the scalar telescoping identity of V105. -/
theorem v108_scale_weight_identity (b t : ℝ) (n : ℤ)
    (hb : 0 < b) :
    (b:ℂ)⁻¹ * (v104Scale b n:ℂ)⁻¹ *
      (v97PhiJet 4 (t/v104Scale b n):ℂ) =
      (v105ScaleSlice (v97PhiJet 4) ((2:ℝ)^(-n:ℤ)) t b : ℂ) := by
  rw [v104_scale_eq]
  unfold v105ScaleSlice
  push_cast
  have hc : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd : (((2:ℝ)^(-n:ℤ):ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show (2:ℝ)^(-n:ℤ) ≠ 0 by positivity)
  field_simp [hc,hd] <;> ring

end OpenAI086.Native

namespace OpenAI086.Native
open MeasureTheory Set Filter intervalIntegral
open scoped BigOperators

/-- Oddness of the fourth derivative gives the exact removable value at
zero in the scalar scale identity. -/
theorem v108_phi_fourth_zero : v97PhiJet 4 0 = 0 := by
  have he : (fun t => v97Phi (-t)) = fun t => -v97Phi t := funext v97_phi_odd
  have h := iteratedDeriv_comp_neg 4 v97Phi (0:ℝ)
  rw [he] at h
  have hn : iteratedDeriv 4 (fun t => -v97Phi t) 0 = -iteratedDeriv 4 v97Phi 0 := by simp
  rw [hn] at h
  norm_num [smul_eq_mul] at h
  change v97PhiJet 4 0 = 0
  linarith

/-- Scalar integration in b at every t, including the totalized value
at t=0. This is the signed scale multiplier, with its paper orientation. -/
theorem v108_scalar_window (t : ℝ) (d : ℤ) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∫ b in Icc (1:ℝ) 2,
      v105ScaleSlice (v97PhiJet 4) ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) t b) =
      (v97PhiJet 3 (t/(2*(2:ℝ)^(-(d+(N:ℤ)):ℤ)))-v97PhiJet 3 (t/(2*(2:ℝ)^(-d:ℤ))))/t := by
  by_cases ht : t = 0
  · simp [ht,v105ScaleSlice,v108_phi_fourth_zero]
  · simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact v105_concrete_dyadic_telescope t ht d N

/-- One complete physical-depth contribution, integrated in b after
summing all spatial translates in the common finite window. -/
def v108DepthIntegral (n : ℤ) (M : ℕ) (f : Fin 4 → ℝ → ℂ) : ℂ :=
  ∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ *
    ∑ i ∈ Finset.range (2*M+1), (outerDyadicScale (128*b) n:ℂ) *
      fourLinearLocalForm (outerDyadicScale (128*b) n)
        (outerRescaledKernel v98OmegaJet v97PhiJet 128 (v104Scale b n) ((i:ℤ)-(M:ℤ))) f

/-- Identification of the signed, weighted depth contribution with the
integral of the actual scalar scale density. M is chosen uniformly over
b by the already established finite spatial window lemma. -/
theorem v108_depth_integral_identity (n : ℤ) (M : ℕ)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hwindow : ∀ b ∈ Icc (1:ℝ) 2, ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel v98OmegaJet v97PhiJet
        (x/v104Scale b n + (M:ℝ) - (i:ℝ)) (t/v104Scale b n)) =
        v97PhiJet 4 (t/v104Scale b n)) :
    v108DepthIntegral n M f = ∫ z : ℝ × ℝ, ∫ b in Icc (1:ℝ) 2,
      (v105ScaleSlice (v97PhiJet 4) ((2:ℝ)^(-n:ℤ)) z.2 b:ℂ) * v108Progression f z := by
  unfold v108DepthIntegral
  rw [← v108_scale_fubini _ (by positivity) f hf B R hB hb hzero]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with b hbi
  have hbp : 0 < b := by linarith [hbi.1]
  have ha : 0 < v104Scale b n := by rw [v104_scale_eq]; positivity
  have hr : outerDyadicScale (128*b) n = 128*v104Scale b n := by
    unfold v104Scale
    ring
  conv_lhs => rw [hr, v108_fixed_scale_integral _ ha M f hf B R hB hb hzero (hwindow b hbi)]
  rw [← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [← mul_assoc,v108_scale_weight_identity b z.2 n hbp]

/-- A finite collection of genuine dyadic depth contributions, with a
possibly different spatial window at each depth. No Fubini assumption
is passed through the theorem interface. -/
theorem v108_consecutive_reconstruction (d : ℤ) (N : ℕ)
    (M : ℕ → ℕ) (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hwindow : ∀ k ∈ Finset.range N, ∀ b ∈ Icc (1:ℝ) 2, ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M k+1), outerKernel v98OmegaJet v97PhiJet
        (x/v104Scale b (d+(k:ℤ)) + (M k:ℝ) - (i:ℝ))
        (t/v104Scale b (d+(k:ℤ)))) = v97PhiJet 4 (t/v104Scale b (d+(k:ℤ)))) :
    (∑ k ∈ Finset.range N, v108DepthIntegral (d+(k:ℤ)) (M k) f) =
      ∫ z : ℝ × ℝ,
        (((v97PhiJet 3 (z.2/(2*(2:ℝ)^(-(d+(N:ℤ)):ℤ))) -
           v97PhiJet 3 (z.2/(2*(2:ℝ)^(-d:ℤ)))) / z.2 : ℝ):ℂ) * v108Progression f z := by
  let G (k : ℕ) (z : ℝ × ℝ) := ∫ b in Icc (1:ℝ) 2,
    (v105ScaleSlice (v97PhiJet 4) ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) z.2 b:ℂ) * v108Progression f z
  have hG (k : ℕ) : Integrable (G k) (volume : Measure (ℝ × ℝ)) := by
    have h := v108_joint_scale_integrable ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) (by positivity)
      f hf B R hB hb hzero
    rw [Measure.volume_eq_prod] at h
    have hi := h.integral_prod_right
    simpa only [G,v108ScaleDensity,integral_indicator measurableSet_Icc] using hi
  calc
    _ = ∑ k ∈ Finset.range N, ∫ z, G k z := by
      apply Finset.sum_congr rfl
      intro k hk
      exact v108_depth_integral_identity (d+(k:ℤ)) (M k) f hf B R hB hb hzero (hwindow k hk)
    _ = ∫ z, ∑ k ∈ Finset.range N, G k z := by
      rw [integral_finsetSum _ (fun k _ => hG k)]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [G, integral_mul_const, ← Finset.sum_mul, integral_complex_ofReal, ← Complex.ofReal_sum]
      rw [v108_scalar_window]

/-- Construct the spatial windows rather than assume their existence.
This is the finite, unpaired continuous reconstruction statement. -/
theorem v108_exists_consecutive_reconstruction (d : ℤ) (N : ℕ)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0) :
    ∃ M : ℕ → ℕ,
      (∑ k ∈ Finset.range N, v108DepthIntegral (d+(k:ℤ)) (M k) f) =
      ∫ z : ℝ × ℝ,
        (((v97PhiJet 3 (z.2/(2*(2:ℝ)^(-(d+(N:ℤ)):ℤ))) -
           v97PhiJet 3 (z.2/(2*(2:ℝ)^(-d:ℤ)))) / z.2 : ℝ):ℂ) * v108Progression f z := by
  classical
  let M (k : ℕ) := Classical.choose (v104_uniform_spatial_window R hR (d+(k:ℤ)))
  refine ⟨M,v108_consecutive_reconstruction d N M f hf B R hB hb hzero ?_⟩
  intro k _
  exact Classical.choose_spec (v104_uniform_spatial_window R hR (d+(k:ℤ)))

end OpenAI086.Native

/-! V108.1: bridge the actual reconstructed finite windows to the
uniform C_N estimate, with a cofinal symmetric dyadic scale sequence.
All declarations are source candidates pending pinned kernel verification. -/
namespace OpenAI086.Native
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

/-- Inject a physical-depth translate index into the original finite family. -/
def v1081DepthEmbedding (d : ℤ) (k M : ℕ) : ℕ ↪ ℤ × ℤ where
  toFun i := (d+(k:ℤ),(i:ℤ)-(M:ℤ))
  inj' := by
    intro i j h
    have hh := congrArg Prod.snd h
    simp at hh
    exact_mod_cast hh

def v1081DepthFamily (d : ℤ) (k M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (2*M+1)).map (v1081DepthEmbedding d k M)

def v1081WindowFamily (d : ℤ) (N : ℕ) (M : ℕ → ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range N).biUnion (fun k => v1081DepthFamily d k (M k))

theorem v1081_depth_family_mem (d : ℤ) (k M : ℕ) (p : ℤ × ℤ)
    (hp : p ∈ v1081DepthFamily d k M) : p.1 = d+(k:ℤ) := by
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hp
  exact (congrArg Prod.fst hi).symm

theorem v1081_family_depth (d : ℤ) (N : ℕ) (M : ℕ → ℕ) (p : ℤ × ℤ)
    (hp : p ∈ v1081WindowFamily d N M) : d ≤ p.1 ∧ p.1 < d+(N:ℤ) := by
  obtain ⟨k,hk,hp'⟩ := Finset.mem_biUnion.mp hp
  rw [v1081_depth_family_mem d k (M k) p hp']
  have hk' : k < N := Finset.mem_range.mp hk
  constructor <;> omega

/-- Exact regrouping; different depths have disjoint translate families. -/
theorem v1081_signed_family (d : ℤ) (N : ℕ) (M : ℕ → ℕ)
    (f : Fin 4 → ℝ → ℂ) (b : ℝ) :
    v104SignedTranslateSum (v1081WindowFamily d N M) f b =
      ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (2*M k+1),
        (outerDyadicScale (128*b) (d+(k:ℤ)):ℂ) *
        fourLinearLocalForm (outerDyadicScale (128*b) (d+(k:ℤ)))
          (outerRescaledKernel v98OmegaJet v97PhiJet 128
            (v104Scale b (d+(k:ℤ))) ((i:ℤ)-(M k:ℤ))) f := by
  classical
  have hdis : ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => v1081DepthFamily d k (M k)) := by
    intro k hk l hl hkl
    apply Finset.disjoint_left.mpr
    intro p hp hpl
    have h1 := v1081_depth_family_mem d k (M k) p hp
    have h2 := v1081_depth_family_mem d l (M l) p hpl
    exact hkl (by omega)
  unfold v104SignedTranslateSum v1081WindowFamily
  rw [Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro k _
  rw [v1081DepthFamily,Finset.sum_map] <;> rfl

/-- The exact integrand used by V108, before integrating in b. -/
def v1081DepthSlice (n : ℤ) (M : ℕ) (f : Fin 4 → ℝ → ℂ) (b : ℝ) : ℂ :=
  (b:ℂ)⁻¹ * ∑ i ∈ Finset.range (2*M+1), (outerDyadicScale (128*b) n:ℂ) *
    fourLinearLocalForm (outerDyadicScale (128*b) n)
      (outerRescaledKernel v98OmegaJet v97PhiJet 128 (v104Scale b n) ((i:ℤ)-(M:ℤ))) f

/-- Pointwise version of V108's depth identity on the b interval. -/
theorem v1081_depth_slice_eq (n : ℤ) (M : ℕ) (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ j, Measurable (f j)) (B R : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j x, ‖f j x‖ ≤ B) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hw : ∀ b ∈ Icc (1:ℝ) 2, ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel v98OmegaJet v97PhiJet
        (x/v104Scale b n + (M:ℝ) - (i:ℝ)) (t/v104Scale b n)) =
        v97PhiJet 4 (t/v104Scale b n)) (b : ℝ) (hbi : b ∈ Icc (1:ℝ) 2) :
    v1081DepthSlice n M f b = ∫ z : ℝ × ℝ,
      (v105ScaleSlice (v97PhiJet 4) ((2:ℝ)^(-n:ℤ)) z.2 b:ℂ) * v108Progression f z := by
  have hbp : 0 < b := by linarith [hbi.1]
  have ha : 0 < v104Scale b n := by rw [v104_scale_eq]; positivity
  have hr : outerDyadicScale (128*b) n = 128*v104Scale b n := by
    unfold v104Scale
    ring
  unfold v1081DepthSlice
  rw [hr, v108_fixed_scale_integral _ ha M f hf B R hB hb hzero (hw b hbi)]
  rw [← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [← mul_assoc,v108_scale_weight_identity b z.2 n hbp]

/-- Integrability of each depth as a function of b, from the joint density. -/
theorem v1081_depth_slice_integrable (n : ℤ) (M : ℕ) (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ j, Measurable (f j)) (B R : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j x, ‖f j x‖ ≤ B) (hzero : ∀ x, R < |x| → f 0 x = 0)
    (hw : ∀ b ∈ Icc (1:ℝ) 2, ∀ x, |x| ≤ R → ∀ t : ℝ,
      (∑ i ∈ Finset.range (2*M+1), outerKernel v98OmegaJet v97PhiJet
        (x/v104Scale b n + (M:ℝ) - (i:ℝ)) (t/v104Scale b n)) =
        v97PhiJet 4 (t/v104Scale b n)) :
    IntegrableOn (v1081DepthSlice n M f) (Icc (1:ℝ) 2) := by
  have h := v108_joint_scale_integrable ((2:ℝ)^(-n:ℤ)) (by positivity)
    f hf B R hB hb hzero
  rw [Measure.volume_eq_prod] at h
  have hi := h.integral_prod_left
  have he : (fun b => ∫ z : ℝ × ℝ, v108ScaleDensity ((2:ℝ)^(-n:ℤ)) f (b,z)) =
      (Icc (1:ℝ) 2).indicator (v1081DepthSlice n M f) := by
    funext b
    by_cases hbi : b ∈ Icc (1:ℝ) 2
    · simp only [v108ScaleDensity,Set.indicator_of_mem hbi]
      exact (v1081_depth_slice_eq n M f hf B R hB hb hzero hw b hbi).symm
    · simp [v108ScaleDensity,hbi]
  rw [he] at hi
  exact (integrable_indicator_iff measurableSet_Icc).mp hi

/-- Unpaired scale window with the exact signed endpoint convention. -/
def v1081RawKernel (A B t : ℝ) : ℂ :=
  (((v97PhiJet 3 (t/A) - v97PhiJet 3 (t/B))/t : ℝ):ℂ)

def v1081RawWindow (A B : ℝ) (f : Fin 4 → ℝ → ℂ) : ℂ :=
  ∫ z : ℝ × ℝ, v1081RawKernel A B z.2 * v108Progression f z

/-- Choose the actual spatial windows and use ONE uniform C_N estimate,
not a sum of N individual estimates. -/
theorem v1081_reconstructed_uniform (d : ℤ) (N : ℕ)
    (q : ℝ) (hq : 2 ≤ q) (C : ℝ≥0∞)
    (hC : ∀ n, v41CN (1/6) v106RegularConstant q n ≤ C)
    (f : Fin 4 → ℝ → ℂ) (hf : ∀ j, Measurable (f j))
    (hlp : ∀ j, MemLp (f j) (ENNReal.ofReal q) volume)
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hb : ∀ j x, ‖f j x‖ ≤ B)
    (hzero : ∀ x, R < |x| → f 0 x = 0) (ht : v41MaximalIntegral q f ≠ ⊤) :
    ENNReal.ofReal ‖v1081RawWindow (2*(2:ℝ)^(-(d+(N:ℤ)):ℤ))
      (2*(2:ℝ)^(-d:ℤ)) f‖ ≤ 387 * (C * v41MaximalIntegral q f) := by
  classical
  let M (k : ℕ) := Classical.choose (v104_uniform_spatial_window R hR (d+(k:ℤ)))
  have hw (k : ℕ) := Classical.choose_spec (v104_uniform_spatial_window R hR (d+(k:ℤ)))
  have hi (k : ℕ) : IntegrableOn (v1081DepthSlice (d+(k:ℤ)) (M k) f) (Icc (1:ℝ) 2) :=
    v1081_depth_slice_integrable _ _ f hf B R hB hb hzero (hw k)
  have he := v108_consecutive_reconstruction d N M f hf B R hB hb hzero (fun k _ => hw k)
  have hs : (∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ *
      v104SignedTranslateSum (v1081WindowFamily d N M) f b) =
      ∑ k ∈ Finset.range N, v108DepthIntegral (d+(k:ℤ)) (M k) f := by
    have heq (b : ℝ) : (b:ℂ)⁻¹ * v104SignedTranslateSum (v1081WindowFamily d N M) f b =
        ∑ k ∈ Finset.range N, v1081DepthSlice (d+(k:ℤ)) (M k) f b := by
      rw [v1081_signed_family,Finset.mul_sum] <;> rfl
    simp_rw [heq]
    rw [integral_finsetSum _ (fun k _ => hi k)] <;> rfl
  have hr : (∫ b in Icc (1:ℝ) 2, (b:ℂ)⁻¹ *
      v104SignedTranslateSum (v1081WindowFamily d N M) f b) =
      v1081RawWindow (2*(2:ℝ)^(-(d+(N:ℤ)):ℤ)) (2*(2:ℝ)^(-d:ℤ)) f :=
    hs.trans he
  rw [← hr]
  exact v106_signed_uniform_bound _ N d q hq C hC f hlp R hR hzero ht
    (v1081_family_depth d N M)

/-- Raw integrability obtained from the integrated scale slices themselves. -/
theorem v1081_raw_integrable (d : ℤ) (N : ℕ) (f : Fin 4 → ℝ → ℂ)
    (hf : ∀ j, Measurable (f j)) (B R : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j x, ‖f j x‖ ≤ B) (hzero : ∀ x, R < |x| → f 0 x = 0) :
    Integrable (fun z : ℝ × ℝ => v1081RawKernel
      (2*(2:ℝ)^(-(d+(N:ℤ)):ℤ)) (2*(2:ℝ)^(-d:ℤ)) z.2 * v108Progression f z) := by
  let G (k : ℕ) (z : ℝ × ℝ) := ∫ b in Icc (1:ℝ) 2,
    (v105ScaleSlice (v97PhiJet 4) ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) z.2 b:ℂ) * v108Progression f z
  have hG (k : ℕ) : Integrable (G k) (volume : Measure (ℝ × ℝ)) := by
    have h := v108_joint_scale_integrable ((2:ℝ)^(-(d+(k:ℤ)):ℤ)) (by positivity)
      f hf B R hB hb hzero
    rw [Measure.volume_eq_prod] at h
    have hi := h.integral_prod_right
    simpa only [G,v108ScaleDensity,integral_indicator measurableSet_Icc] using hi
  have hi : Integrable (fun z => ∑ k ∈ Finset.range N, G k z) :=
    integrable_finsetSum _ (fun k _ => hG k)
  apply hi.congr
  filter_upwards [] with z
  simp only [G,integral_mul_const,← Finset.sum_mul,integral_complex_ofReal,← Complex.ofReal_sum]
  rw [v108_scalar_window] <;> rfl

end OpenAI086.Native

namespace OpenAI086.Native
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

/-- Compact bounded test in slot zero and the original Schwartz inputs. -/
def v1081TestInputs (f : ℝ → ℂ) (a b c : V25S) : Fin 4 → ℝ → ℂ :=
  ![f,(fun x => a x),(fun x => b x),(fun x => c x)]

theorem v1081_test_measurable (f : ℝ → ℂ) (hf : Measurable f) (a b c : V25S) :
    ∀ j, Measurable (v1081TestInputs f a b c j) := by
  intro j
  fin_cases j <;> simp [v1081TestInputs] <;> first | exact hf | exact Continuous.measurable (by fun_prop)

theorem v1081_test_bounded (f : ℝ → ℂ) (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : V25S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, ‖v1081TestInputs f a b c j x‖ ≤ B := by
  let A := (SchwartzMap.seminorm ℝ 0 0) a
  let B := (SchwartzMap.seminorm ℝ 0 0) b
  let C := (SchwartzMap.seminorm ℝ 0 0) c
  have ha : 0 ≤ A := by positivity
  have hb' : 0 ≤ B := by positivity
  have hc : 0 ≤ C := by positivity
  refine ⟨1+A+B+C,by positivity,?_⟩
  intro j x
  fin_cases j
  · exact (hb x).trans (by linarith)
  · exact (schwartz_value_bounded_by_seminorm a x).trans (by linarith)
  · exact (schwartz_value_bounded_by_seminorm b x).trans (by linarith)
  · exact (schwartz_value_bounded_by_seminorm c x).trans (by linarith)

/-- Compact support supplies the finite-measure hypothesis of MemLp.of_bound. -/
theorem v1081_compact_test_memLp (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (R : ℝ) (hz : ∀ x, R < |x| → f x = 0)
    (p : ℝ≥0∞) : MemLp f p volume := by
  let S := Icc (-R) R
  have hS : MeasurableSet S := measurableSet_Icc
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict S) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)) : volume S < ⊤)⟩
  have hi : MemLp f p ((volume : Measure ℝ).restrict S) :=
    MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have he : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      apply (hz x _).symm
      exact lt_of_not_ge (fun h => hx (abs_le.mp h))
  rw [← he]
  exact (memLp_indicator_iff_restrict hS).2 hi

theorem v1081_test_memLp (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (R : ℝ) (hz : ∀ x, R < |x| → f x = 0)
    (a b c : V25S) (p : ℝ≥0∞) : ∀ j, MemLp (v1081TestInputs f a b c j) p volume := by
  intro j
  fin_cases j
  · exact v1081_compact_test_memLp f hf hb R hz p
  · exact ⟨a.continuous.aestronglyMeasurable,a.eLpNorm_lt_top⟩
  · exact ⟨b.continuous.aestronglyMeasurable,b.eLpNorm_lt_top⟩
  · exact ⟨c.continuous.aestronglyMeasurable,c.eLpNorm_lt_top⟩

/-- Reflect the raw plus progression: the minus-oriented multiplier is
psi(t/B)-psi(t/A), with precisely one half of the paired numerator. -/
def v1081Multiplier (A B t : ℝ) : ℝ := v97PhiJet 3 (t/B) - v97PhiJet 3 (t/A)

def v1081PairedWindow (A B : ℝ) (f : ℝ → ℂ) (a b c : V25S) : ℂ :=
  (2:ℂ)⁻¹ * ∫ z : ℝ × ℝ, (v1081Multiplier A B z.2 : ℂ) *
    (f z.1 * v25Pair a b c z.1 z.2) ∂((volume : Measure ℝ).prod volume)

theorem v1081_reflect_pointwise (A B : ℝ) (f : ℝ → ℂ) (a b c : V25S) (x t : ℝ) :
    v1081RawKernel A B t * v108Progression (v1081TestInputs f a b c) (x,t) +
    v1081RawKernel A B (-t) * v108Progression (v1081TestInputs f a b c) (x,-t) =
      (v1081Multiplier A B t:ℂ) * (f x * v25Pair a b c x t) := by
  simp [v1081RawKernel,v1081Progression,v1081TestInputs,v1081Multiplier,
    Fin.prod_univ_succ,progressionCoordinate,v25Pair,pairedHilbertKernel,
    symmetricTripleNumerator,neg_div,v97_phi_third_even,div_eq_mul_inv,mul_neg,add_neg_eq_sub] <;> ring

/-- Fubini and measure-preserving reflection, with raw integrability supplied
by the finite scale-density theorem (not by totalized integration). -/
theorem v1081_raw_eq_paired (A B : ℝ) (f : ℝ → ℂ) (a b c : V25S)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hi : Integrable (fun z : ℝ × ℝ => v1081RawKernel A B z.2 *
      v108Progression (v1081TestInputs f a b c) z)) :
    v1081RawWindow A B (v1081TestInputs f a b c) = v1081PairedWindow A B f a b c := by
  let K (z : ℝ × ℝ) := v1081RawKernel A B z.2 * v108Progression (v1081TestInputs f a b c) z
  let G (z : ℝ × ℝ) := (v1081Multiplier A B z.2:ℂ) * (f z.1 * v25Pair a b c z.1 z.2)
  have hK : Integrable K ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hi
  have hslice : ∀ᵐ x ∂(volume : Measure ℝ), Integrable (fun t => K (x,t)) := by
    first | exact hK.prod_right_ae | exact hK.ae_integrable_prod_right | exact?
  have hG : Integrable G ((volume : Measure ℝ).prod volume) := by
    have hbase := outer_test_pair_integrable f hf hb a b c
    obtain ⟨M,hM0,hM⟩ := v98_phi_third_bounded
    have hc : Continuous (v97PhiJet 3) :=
      ContDiff.continuous_iteratedDeriv 3 (v97_phi_smooth 3) (by rfl)
    have hm : Measurable (fun z : ℝ × ℝ => (v1081Multiplier A B z.2:ℂ)) := by
      unfold v1081Multiplier
      fun_prop
    apply (hbase.norm.const_mul (2*M)).mono' (hm.aestronglyMeasurable.mul hbase.aestronglyMeasurable)
    filter_upwards [] with z
    rw [G,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold v1081Multiplier
    have hh := abs_sub_le (v97PhiJet 3 (z.2/B)) 0 (v97PhiJet 3 (z.2/A))
    rw [sub_zero,zero_sub,abs_neg] at hh
    exact hh.trans (by linarith [hM (z.2/B),hM (z.2/A)])
  have he : (∫ z, G z ∂((volume : Measure ℝ).prod volume)) = 2 * ∫ z, K z ∂((volume : Measure ℝ).prod volume) := by
    rw [integral_prod _ hG,integral_prod _ hK,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hslice] with x hx
    have hp : (fun t => G (x,t)) = fun t => K (x,t) + K (x,-t) := by
      funext t
      exact (v1081_reflect_pointwise A B f a b c x t).symm
    rw [hp,integral_add hx hx.comp_neg,integral_neg_eq_self (fun t => K (x,t)) volume]
    ring
  unfold v1081RawWindow v1081PairedWindow
  rw [Measure.volume_eq_prod]
  change (∫ z, K z ∂((volume : Measure ℝ).prod volume)) = _
  rw [show (fun z : ℝ × ℝ => (v1081Multiplier A B z.2:ℂ) * (f z.1 * v25Pair a b c z.1 z.2)) = G from rfl,he]
  ring

/-- Exact symmetric dyadic endpoints: depths [1-n,1+n) give scales
[2^(-n),2^n]. No rounding of an arbitrary continuous window is needed. -/
theorem v1081_dyadic_endpoints (n : ℕ) :
    2*(2:ℝ)^(-((1-(n:ℤ))+((2*n:ℕ):ℤ)):ℤ) = ((2:ℝ)^n)⁻¹ ∧
    2*(2:ℝ)^(-(1-(n:ℤ)):ℤ) = (2:ℝ)^n := by
  constructor
  · have he : (-((1-(n:ℤ))+((2*n:ℕ):ℤ)):ℤ) = -1-(n:ℤ) := by push_cast; ring
    rw [he,sub_eq_add_neg,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_neg,zpow_natCast]
    norm_num <;> ring
  · have he : (-(1-(n:ℤ)):ℤ) = -1+(n:ℤ) := by ring
    rw [he,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
    norm_num <;> ring

/-- Pointwise cofinal multiplier convergence, using actual compact support. -/
theorem v1081_dyadic_multiplier_limit (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => v1081Multiplier ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) t) atTop
      (𝓝 (v97PhiJet 3 0)) := by
  have hr : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hs : Tendsto (fun n : ℕ => t/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := t)).mul
      (tendsto_inv_atTop_zero.comp hr)
  have hc : Continuous (v97PhiJet 3) :=
    ContDiff.continuous_iteratedDeriv 3 (v97_phi_smooth 3) (by rfl)
  have h1 := hc.continuousAt.tendsto.comp hs
  have hz : ∀ᶠ n : ℕ in atTop, v97PhiJet 3 (t/((2:ℝ)^n)⁻¹) = 0 := by
    filter_upwards [(tendsto_atTop.1 hr) (3/|t|+1)] with n hn
    apply v97_phi_jet_support 3
    rw [div_inv_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
    have hh : 3/|t| ≤ (2:ℝ)^n := by linarith
    simpa [mul_comm] using (div_le_iff₀ (abs_pos.mpr ht)).1 hh
  have h2 : Tendsto (fun n : ℕ => v97PhiJet 3 (t/((2:ℝ)^n)⁻¹)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hz.mono (fun n hn => hn.symm))
  simpa [v1081Multiplier] using h1.sub h2

/-- Dominated convergence on the cofinal dyadic windows. The integrable
majorant is the original paired Schwartz kernel, independent of n. -/
theorem v1081_dyadic_paired_limit (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : V25S) :
    Tendsto (fun n : ℕ => v1081PairedWindow ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) f a b c)
      atTop (𝓝 ((6:ℂ)* ∫ x, f x * v25T a b c x)) := by
  let μ := (volume : Measure ℝ).prod volume
  let G (z : ℝ × ℝ) := f z.1 * v25Pair a b c z.1 z.2
  obtain ⟨M,hM0,hM⟩ := v98_phi_third_bounded
  have hG : Integrable G μ := outer_test_pair_integrable f hf hb a b c
  have hc : Continuous (v97PhiJet 3) :=
    ContDiff.continuous_iteratedDeriv 3 (v97_phi_smooth 3) (by rfl)
  have hlim : Tendsto (fun n : ℕ => ∫ z, (v1081Multiplier ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) z.2:ℂ) * G z ∂μ)
      atTop (𝓝 (∫ z, (6:ℂ)*G z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => (2*M)*‖G z‖)
    · intro n
      have hm : Measurable (fun z : ℝ × ℝ => (v1081Multiplier ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) z.2:ℂ)) := by
        unfold v1081Multiplier
        fun_prop
      exact hm.aestronglyMeasurable.mul hG.aestronglyMeasurable
    · exact hG.norm.const_mul _
    · intro n
      filter_upwards [] with z
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold v1081Multiplier
      have hh := abs_sub_le (v97PhiJet 3 (z.2/(2:ℝ)^n)) 0 (v97PhiJet 3 (z.2/((2:ℝ)^n)⁻¹))
      rw [sub_zero,zero_sub,abs_neg] at hh
      exact hh.trans (by linarith [hM (z.2/(2:ℝ)^n),hM (z.2/((2:ℝ)^n)⁻¹)])
    · filter_upwards [] with z
      by_cases ht : z.2 = 0
      · have h0 : G z = 0 := by simp [G,v25Pair,ht,pairedHilbertKernel_zero]
        simp [h0]
      · have h := v1081_dyadic_multiplier_limit z.2 ht
        have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp h
        simpa [v97_phi_third_at_zero] using h'.mul (tendsto_const_nhds (x := G z))
  have he : (2:ℂ)⁻¹ * (∫ z, (6:ℂ)*G z ∂μ) = (6:ℂ)* ∫ x, f x * v25T a b c x := by
    rw [integral_const_mul,integral_prod _ hG]
    simp only [G,v25T,integral_const_mul]
    rw [show (fun x => f x * ((2:ℂ)⁻¹ * ∫ t, v25Pair a b c x t)) =
      fun x => (2:ℂ)⁻¹ * (f x * ∫ t, v25Pair a b c x t) from by funext x; ring,integral_const_mul]
    ring
  rw [← he]
  exact (tendsto_const_nhds (x := (2:ℂ)⁻¹)).mul hlim

end OpenAI086.Native

namespace OpenAI086.Native
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

/-- The exact Schwartz test class, with the scalar maximal estimate V107. -/
theorem v1081_test_maximal (q : ℝ) (hq : 0 < q) (hq3 : q < 3)
    (f : ℝ → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (a b c : V25S) :
    v41MaximalIntegral q (v1081TestInputs f a b c) ≤
      v107StrongConstant (3/q) * ENNReal.ofReal ‖v24SchwartzEmbedding a‖ *
        ENNReal.ofReal ‖v24SchwartzEmbedding b‖ * ENNReal.ofReal ‖v24SchwartzEmbedding c‖ := by
  have hm (j : Fin 4) : Measurable (outerDensity q (v1081TestInputs f a b c j)) := by
    unfold outerDensity
    have h := v1081_test_measurable f hf a b c j
    fun_prop
  have hb' (x : ℝ) : ENNReal.ofReal ‖v1081TestInputs f a b c 0 x‖ ≤ 1 := by
    simpa [v1081TestInputs] using ENNReal.ofReal_le_ofReal (hb x)
  have h := v107_maximal_integral_cubic q hq hq3 (v1081TestInputs f a b c) 1 hb' hm
  simpa [v1081TestInputs,v104_schwartz_cubic_norm] using h

/-- Uniform paired-window bound deduced from Theorem 2.2, with the same
constant for every depth range. No extra window bound is a hypothesis. -/
theorem v1081_uniform_dyadic_windows (q : ℝ) (hq : 2 < q) (hq3 : q < 3)
    (C : ℝ≥0∞) (hCfin : C < ⊤)
    (hC : ∀ n, v41CN (1/6) v106RegularConstant q n ≤ C)
    (f : ℝ → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (R : ℝ) (hR : 0 ≤ R) (hz : ∀ x, R < |x| → f x = 0) (a b c : V25S) (n : ℕ) :
    ‖v1081PairedWindow ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) f a b c‖ ≤
      (387 * (C * v107StrongConstant (3/q))).toReal *
        ‖v24SchwartzEmbedding a‖ * ‖v24SchwartzEmbedding b‖ * ‖v24SchwartzEmbedding c‖ := by
  let g := v1081TestInputs f a b c
  have hq0 : 0 < q := by linarith
  have hg := v1081_test_measurable f hf a b c
  obtain ⟨B,hB,hgB⟩ := v1081_test_bounded f hb a b c
  have hgz (x : ℝ) (hx : R < |x|) : g 0 x = 0 := hz x hx
  have hlp := v1081_test_memLp f hf hb R hz a b c (ENNReal.ofReal q)
  have hmax := v1081_test_maximal q hq0 hq3 f hf hb a b c
  have hs : v107StrongConstant (3/q) ≠ ⊤ :=
    (v107_strong_constant_finite _ ((lt_div_iff₀ hq0).2 (by simpa using hq3))).ne
  have hfinite : v41MaximalIntegral q g ≠ ⊤ := by
    apply ne_of_lt (lt_of_le_of_lt hmax _)
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hs ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hw := v1081_reconstructed_uniform (1-(n:ℤ)) (2*n) q hq.le C hC g hg hlp B R hB hR hgB hgz hfinite
  have hi := v1081_raw_integrable (1-(n:ℤ)) (2*n) g hg B R hB hgB hgz
  obtain ⟨hA,hD⟩ := v1081_dyadic_endpoints n
  rw [hA,hD] at hw hi
  rw [v1081_raw_eq_paired _ _ f a b c hf hb hi] at hw
  let K : ℝ≥0∞ := 387 * (C * v107StrongConstant (3/q))
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hCfin.ne hs)
  have he : ENNReal.ofReal ‖v1081PairedWindow ((2:ℝ)^n)⁻¹ ((2:ℝ)^n) f a b c‖ ≤
      K * ENNReal.ofReal ‖v24SchwartzEmbedding a‖ * ENNReal.ofReal ‖v24SchwartzEmbedding b‖ *
        ENNReal.ofReal ‖v24SchwartzEmbedding c‖ := by
    calc
      _ ≤ 387*(C*v41MaximalIntegral q g) := hw
      _ ≤ 387*(C*(v107StrongConstant (3/q) * ENNReal.ofReal ‖v24SchwartzEmbedding a‖ *
          ENNReal.ofReal ‖v24SchwartzEmbedding b‖ * ENNReal.ofReal ‖v24SchwartzEmbedding c‖)) :=
        _root_.mul_le_mul_right (_root_.mul_le_mul_right hmax C) 387
      _ = _ := by dsimp [K]; ac_rfl
  have hright : K * ENNReal.ofReal ‖v24SchwartzEmbedding a‖ * ENNReal.ofReal ‖v24SchwartzEmbedding b‖ *
        ENNReal.ofReal ‖v24SchwartzEmbedding c‖ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hright he
  simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _),K] using hreal

/-- The exact second implication of Lemma 2.4, conditional ONLY on its
stated Theorem 2.2 premise at the chosen concrete admissibility constants. -/
theorem v1081_compact_tests_of_uniform (h : V41UniformLocalGoal (1/6) v106RegularConstant) :
    CompactTestingBound := by
  obtain ⟨q,hq,hq3,C,hCfin,hC⟩ := h
  let K : ℝ := (387 * (C * v107StrongConstant (3/q))).toReal
  refine ⟨K/6,by positivity,?_⟩
  intro a b c f hf hb hk
  obtain ⟨r,hr⟩ := hk
  have hz (x : ℝ) (hx : (r:ℝ) < |x|) : f x = 0 := by
    apply hr x
    intro hm
    exact (not_le_of_gt hx) (abs_le.mpr hm)
  have hw (n : ℕ) := v1081_uniform_dyadic_windows q hq hq3 C hCfin hC f hf hb r (by positivity) hz a b c n
  have hlim := le_of_tendsto (v1081_dyadic_paired_limit f hf hb a b c).norm
    (Eventually.of_forall hw)
  rw [norm_mul,show ‖(6:ℂ)‖ = 6 by norm_num] at hlim
  change 6*‖∫ x, f x * v25T a b c x‖ ≤ K*‖v24SchwartzEmbedding a‖*‖v24SchwartzEmbedding b‖*‖v24SchwartzEmbedding c‖ at hlim
  calc
    _ ≤ (K*‖v24SchwartzEmbedding a‖*‖v24SchwartzEmbedding b‖*‖v24SchwartzEmbedding c‖)/6 := by linarith
    _ = _ := by ring

theorem v1081_full_main_of_uniform (h : V41UniformLocalGoal (1/6) v106RegularConstant) :
    V41FullMainGoal := outer_full_main_of_compact_tests (v1081_compact_tests_of_uniform h)

end OpenAI086.Native

namespace OpenAI086.Native

/-- Both implications of Lemma 2.4 composed at the concrete admissibility
constants. Proposition 2.3 is still the unproved mathematical premise. -/
theorem v1081_full_main_of_normalized
    (h : V41NormalizedAbsorptionGoal (1/6) v106RegularConstant) : V41FullMainGoal :=
  v1081_full_main_of_uniform (outer_uniform_of_normalized _ _ (by norm_num) h)

end OpenAI086.Native
