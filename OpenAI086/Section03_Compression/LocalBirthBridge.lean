import OpenAI086.Section03_Compression.BirthSupportedColumns

/-! V212: remove the ambient integrability assumption on the original
physical columns. The paper only defines them on their birth cells.
The auxiliary extension keeps private coordinates constant; the actual
local columns are restrictions of the fully birth-supported extension.
The two extensions agree on every selected cell. -/
noncomputable section
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem v212_auxiliary_on {Ω : Type*} {n : ℕ}
    (birth : Fin n → Set Ω) (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ)
    (i : Fin n) (x : Ω) (hx : x ∈ birth i) :
    v44PrivateColumn (v1113ExtendPhysical birth φ) a i x =
      v44PrivateColumn φ a i x := by
  simp [v44PrivateColumn, v1113ExtendPhysical, Set.indicator_of_mem hx]

theorem v212_auxiliary_off {Ω : Type*} {n : ℕ}
    (birth : Fin n → Set Ω) (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ)
    (i : Fin n) (x : Ω) (hx : x ∉ birth i) :
    v44PrivateColumn (v1113ExtendPhysical birth φ) a i x =
      v44PrivateColumn (fun _ _ => 0) a i x := by
  simp [v44PrivateColumn, v1113ExtendPhysical, Set.indicator_of_notMem hx]

/-- Measurability of the genuine birth extension suffices for the
auxiliary extension. The added term is the constant private direction
restricted to the complement of the birth cell. -/
theorem v212_auxiliary_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (birth : Fin n → Set Ω) (hb : ∀ i, MeasurableSet (birth i))
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (v201BirthColumn birth φ a i) μ) :
    ∀ i, AEStronglyMeasurable
      (v44PrivateColumn (v1113ExtendPhysical birth φ) a i) μ := by
  intro i
  let p : V44Value n := WithLp.toLp 2
    (Fin.cases 0 (fun j : Fin n => if j = i then (a i : ℂ) else 0))
  have hconst : Measurable ((birth i)ᶜ.indicator (fun _ : Ω => p)) :=
    measurable_const.indicator (hb i).compl
  have he : (fun x => v201BirthColumn birth φ a i x +
      (birth i)ᶜ.indicator (fun _ : Ω => p) x) =
      v44PrivateColumn (v1113ExtendPhysical birth φ) a i := by
    funext x
    by_cases hx : x ∈ birth i
    · rw [v201_birth_column_on birth φ a i x hx,
        Set.indicator_of_notMem (show x ∉ (birth i)ᶜ from fun h => h hx), add_zero,
        v212_auxiliary_on birth φ a i x hx]
    · rw [v201_birth_column_off birth φ a i x hx,
        Set.indicator_of_mem (show x ∈ (birth i)ᶜ from hx), zero_add,
        v212_auxiliary_off birth φ a i x hx] <;> rfl
  rw [← he]
  exact (hm i).add hconst.aestronglyMeasurable

/-- Integrability on the ambient root follows without any bound on the
physical coordinate outside its birth set, or on the total label count. -/
theorem v212_auxiliary_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (birth : Fin n → Set Ω)
    (hb : ∀ i, MeasurableSet (birth i)) (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ)
    (D : ℝ) (hD : 0 ≤ D)
    (hm : ∀ i, AEStronglyMeasurable (v201BirthColumn birth φ a i) μ)
    (hcap : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ a i x‖ ≤ D) :
    ∀ i, MemLp (v44PrivateColumn (v1113ExtendPhysical birth φ) a i) 2 μ := by
  intro i
  apply MemLp.of_bound (v212_auxiliary_measurable μ birth hb φ a hm i) (max D |a i|)
  filter_upwards [hcap i] with x hx
  by_cases h : x ∈ birth i
  · rw [v212_auxiliary_on birth φ a i x h]
    exact (hx h).trans (le_max_left _ _)
  · rw [v212_auxiliary_off birth φ a i x h]
    apply le_trans _ (le_max_right D |a i|)
    apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg (a i))).mp
    rw [v56_private_column_norm_sq, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, sq_abs]

/-- On an actual selected local cell both auxiliary and genuine birth
extensions produce the same column in Bochner L². The inclusion only
needs to hold almost everywhere in the root measure. -/
theorem v212_local_columns_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (M : ℕ → Finset (Fin n)) (birth : Fin n → Set Ω)
    (φ : Ω → Fin n → ℂ) (a : Fin n → ℝ)
    (haux : ∀ i, MemLp (v44PrivateColumn (v1113ExtendPhysical birth φ) a i) 2 μ)
    (hactual : ∀ i, MemLp (v201BirthColumn birth φ a i) 2 μ)
    (hsub : ∀ k i, i ∈ M k → ∀ᵐ x ∂μ, x ∈ A → x ∈ birth i) (k : ℕ) :
    v1101LocalColumns μ A hA M (v44PrivateColumn (v1113ExtendPhysical birth φ) a) haux k =
      v1101LocalColumns μ A hA M (v201BirthColumn birth φ a) hactual k := by
  classical
  funext i
  unfold v1101LocalColumns v44L2Columns
  apply Lp.ext
  have hsub' : ∀ᵐ x ∂μ, i ∈ M k → x ∈ A → x ∈ birth i := by
    by_cases hi : i ∈ M k
    · filter_upwards [hsub k i hi] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hi h))
  filter_upwards [MemLp.coeFn_toLp (v1101_masked_memLp μ A hA (M k)
      (v44PrivateColumn (v1113ExtendPhysical birth φ) a) haux i),
    MemLp.coeFn_toLp (v1101_masked_memLp μ A hA (M k)
      (v201BirthColumn birth φ a) hactual i), hsub'] with x hx hy hsubx
  rw [hx, hy]
  by_cases hi : i ∈ M k
  · by_cases hAx : x ∈ A
    · have hb := hsubx hi hAx
      simp only [v1101Masked, if_pos hi, Set.indicator_of_mem hAx]
      rw [v212_auxiliary_on birth φ a i x hb, v201_birth_column_on birth φ a i x hb]
    · simp [v1101Masked, hi, Set.indicator_of_notMem hAx]
  · simp [v1101Masked, hi]

end OpenAI086

namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Birth-local version of the real dyadic compression estimate, with
arbitrarily many labels on different branches and mixed complement factors.
This uses the earlier actual anchor/size-segment construction. -/
theorem v212_subtree_birth_compression {Row : Type*} [Fintype Row] {n : ℕ}
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (V44Value n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ) (hm : ∀ i, AEStronglyMeasurable (v201BirthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ d j c i, active d c → i ∈ mask d j c →
      {x | v1092WordAncestor d (v1092RealLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active d (v1092WordAncestor d p) → active e (v1092WordAncestor e p) →
      mask d j (v1092WordAncestor d p) ⊆ mask e j (v1092WordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (word : List (ℕ × Bool)) (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ r, active (rdepth r).val
      (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (v23RestrictL2 μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1))
        v1092WordAncestor _ _) g) = B r g) :
    Real.sqrt (∑ r, ‖B r (v1112MixedWord (fun j => v44Projection ((v1101LocalColumns μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1)) v1092WordAncestor _ _)
      (fun j => mask (rdepth r).val j (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
      (v201BirthColumn birth φ ε) (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)) j)) z word)‖^2) ≤ (v1112PaperBase D word.length)^(2*(word.length+1))*‖z‖ := by
  classical
  let φ' := v1113ExtendPhysical birth φ
  have hφ' := v212_auxiliary_memLp μ birth hb φ ε D (by linarith) hm hcol
  have hc' : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ' ε i x‖ ≤ D := by
    intro i
    filter_upwards [hcol i] with x hx h
    rw [show v44PrivateColumn φ' ε i x = v44PrivateColumn φ ε i x from
      v212_auxiliary_on birth φ ε i x h]
    exact hx h
  have h := v1113_subtree_compression l w hw N μ hμ z mask active birth hb φ' ε hφ'
    D hD hε hbirth hinherit hpath hc' word rdepth point hactive B hB hlocal
  have hroot : ∀ᵐ x ∂μ, x ∈ Set.Ico l (l+w) := by
    rw [hμ]
    exact ae_restrict_mem measurableSet_Ico
  have heq (r : Row) (j : ℕ) := v212_local_columns_eq μ
    {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
      v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
    (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1))
      v1092WordAncestor _ _)
    (fun j => mask (rdepth r).val j (v1092WordAncestor (rdepth r).val
      (v1092RealLeaf l w (N+1) (point r)))) birth φ ε hφ'
    (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
    (fun k i hi => by
      filter_upwards [hroot] with x hx hcell
      exact hbirth _ _ _ i (hactive r) hi ⟨hcell,hx⟩) j
  -- Equality of the selected L² columns implies equality of their
  -- orthogonal projections and all ordered words, including complements.
  simpa only [φ', heq] using h

end OpenAI086
