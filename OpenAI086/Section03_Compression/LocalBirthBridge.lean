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

/-! V231: connect the actual birth-local compression estimate to the
finite-variation averaging clause on pp. 10 and 13. The integrand is
an actual mixed projection word, not an abstract row estimate. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The common envelope depends on the maximum word length, so identity
factors can be omitted and different parameter values can have different
word lengths. -/
theorem v231_compression_constant_mono (D : ℝ) (hD : 2 ≤ D)
    (k m : ℕ) (hkm : k ≤ m) :
    (v1112PaperBase D k)^(2*(k+1)) ≤ (v1112PaperBase D m)^(2*(m+1)) := by
  have hk := (v1112_base_bounds D hD k k le_rfl).1
  have hm := (v1112_base_bounds D hD m m le_rfl).1
  have hcast : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  have hp : ((k:ℝ)+1)^3 ≤ ((m:ℝ)+1)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hlog : 0 ≤ Real.log (2*D) := Real.log_nonneg (by linarith)
  have hb : v1112PaperBase D k ≤ v1112PaperBase D m := by
    unfold v1112PaperBase
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by norm_num)) hlog
  calc
    _ ≤ (v1112PaperBase D m)^(2*(k+1)) :=
      pow_le_pow_left₀ (by linarith) hb _
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

/-- The actual row-cell word of orthogonal projections of birth-supported
columns. The root uses ordinary Lebesgue L², not a normalized probability
measure or a finite sample model. -/
noncomputable def v231BirthWord {n : ℕ}
    (l w : ℝ) (hw : 0 < w) (N : ℕ) (μ : Measure ℝ)
    (z : Lp (V44Value n) 2 μ)
    (mask : ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (birth : Fin n → Set ℝ) (φ : ℝ → Fin n → ℂ) (a : Fin n → ℝ)
    (hactual : ∀ i, MemLp (v201BirthColumn birth φ a i) 2 μ)
    (d : Fin (N+1)) (x : ℝ) (word : List (ℕ × Bool)) : Lp (V44Value n) 2 μ :=
  v1112MixedWord (fun j => v44Projection (v1101LocalColumns μ
    {y | v1092WordAncestor d.val (v1092RealLeaf l w (N+1) y) =
      v1092WordAncestor d.val (v1092RealLeaf l w (N+1) x)}
    (v1092_cell_measurable (v1092RealLeaf l w (N+1))
      (v1092_real_leaf_measurable l w hw (N+1)) v1092WordAncestor _ _)
    (fun j => mask d.val j (v1092WordAncestor d.val (v1092RealLeaf l w (N+1) x)))
    (v201BirthColumn birth φ a) hactual j)) z word

/-- Integrate actual birth-local mixed words over a parameter space. The
same birth budget controls each mask family; the word may vary with the
parameter, including omitted identities. Integrability is the natural
hypothesis for this Bochner integral. The variation cost is the integral
of the modulus of the density. The pointwise row bound is derived from
V212, not supplied as an extra hypothesis. -/
theorem v231_integrated_birth_compression {S Row : Type*} [MeasurableSpace S]
    [Fintype Row] {n : ℕ} {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)]
    (ν : Measure S) (a : S → ℂ) (ha : Integrable a ν)
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (V44Value n) 2 μ)
    (mask : S → ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : S → ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (v201BirthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ t d j c i, active t d c → i ∈ mask t d j c →
      {x | v1092WordAncestor d (v1092RealLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ t d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active t d (v1092WordAncestor d p) → active t e (v1092WordAncestor e p) →
      mask t d j (v1092WordAncestor d p) ⊆ mask t e j (v1092WordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (m : ℕ) (word : S → List (ℕ × Bool)) (hlen : ∀ t, (word t).length ≤ m)
    (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ t r, active t (rdepth r).val
      (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (v23RestrictL2 μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1))
        v1092WordAncestor _ _) g) = B r g)
    (hF : ∀ r, Integrable (fun t => a t • v231BirthWord l w hw N μ z (mask t)
      birth φ ε (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t)) ν) :
    Real.sqrt (∑ r, ‖B r (∫ t, a t • v231BirthWord l w hw N μ z (mask t)
      birth φ ε (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t) ∂ν)‖^2) ≤
      (v1112PaperBase D m)^(2*(m+1)) * ‖z‖ * (∫ t, ‖a t‖ ∂ν) := by
  classical
  let F : Row → S → Lp (V44Value n) 2 μ := fun r t =>
    v231BirthWord l w hw N μ z (mask t) birth φ ε
      (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t)
  let K : ℝ := (v1112PaperBase D m)^(2*(m+1)) * ‖z‖
  have hb0 := (v1112_base_bounds D hD m m le_rfl).1
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg _)
  have hpoint (t : S) : Real.sqrt (∑ r, ‖B r (F r t)‖^2) ≤ K := by
    have h := v212_subtree_birth_compression l w hw N μ hμ z (mask t) (active t)
      birth hb φ ε hm D hD hε (hbirth t) (hinherit t) hpath hcol
      (word t) rdepth point (hactive t) B hB hlocal
    have hmono := v231_compression_constant_mono D hD (word t).length m (hlen t)
    have h' := h.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg z))
    simpa only [F, K, v231BirthWord] using h'
  have hsquare : ∀ᵐ t ∂ν, (∑ r, ‖B r (F r t)‖^2) ≤ K^2 := by
    apply Filter.Eventually.of_forall
    intro t
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hpoint t) 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h
  have hBF (r : Row) : Integrable (fun t => a t • B r (F r t)) ν := by
    have hh : Integrable (fun t => B r (a t • F r t)) ν :=
      (B r).integrable_comp (hF r)
    simpa only [map_smul] using hh
  have h := v1112_weighted_rows ν (fun r t => B r (F r t)) a ha hBF K hK hsquare
  have he (r : Row) : (∫ t, a t • B r (F r t) ∂ν) = B r (∫ t, a t • F r t ∂ν) := by
    simp only [← map_smul]
    first | exact (B r).integral_comp_comm (hF r) | exact ((B r).integral_comp_comm (hF r)).symm
  have hv : 0 ≤ ∫ t, ‖a t‖ ∂ν := integral_nonneg_of_ae
    (Filter.Eventually.of_forall (fun t => norm_nonneg (a t)))
  calc
    _ ≤ Real.sqrt ((K*(∫ t, ‖a t‖ ∂ν))^2) := by
      apply Real.sqrt_le_sqrt
      simpa only [he, F] using h
    _ = _ := by rw [Real.sqrt_sq (mul_nonneg hK hv)]; rfl

end OpenAI086


/-! V233: finite simple compositions and polar-density integration. The
finite atomic estimate uses the actual birth-supported words, without a
measurability premise on the finite index set. The polar statement uses
an existing representation; it does not assert a Radon--Nikodym theorem. -/
namespace OpenAI086
open MeasureTheory
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Triangle inequality in the heterogeneous row Hilbert sum, proved
by pairing the sum with its vector of norms. Complex atom masses enter
only through their absolute values. -/
theorem v233_atomic_rows {S Row : Type*} [Fintype S] [Fintype Row]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    [∀ r, NormedSpace ℂ (Y r)]
    (G : (r : Row) → S → Y r) (a : S → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hG : ∀ t, Real.sqrt (∑ r, ‖G r t‖^2) ≤ K) :
    Real.sqrt (∑ r, ‖∑ t, a t • G r t‖^2) ≤ K * ∑ t, ‖a t‖ := by
  classical
  let b : Row → ℝ := fun r => ‖∑ t, a t • G r t‖
  let A : ℝ := Real.sqrt (∑ r, (b r)^2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hb0 (r : Row) : 0 ≤ b r := norm_nonneg _
  have hA : A^2 = ∑ r, (b r)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hsum (r : Row) : b r ≤ ∑ t, ‖a t‖ * ‖G r t‖ := by
    simpa only [b, norm_smul] using
      (norm_sum_le (Finset.univ : Finset S) (fun t => a t • G r t))
  have hdot (t : S) : (∑ r, b r * ‖G r t‖) ≤ A*K := by
    have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hG t) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at ht
    have hs := v1112_dot_square b (fun r => ‖G r t‖)
    rw [← hA] at hs
    have hs' := hs.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg A))
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun r _ =>
      mul_nonneg (hb0 r) (norm_nonneg _))) (mul_nonneg hA0 hK)).mp
    simpa only [mul_pow] using hs'
  have henergy : A^2 ≤ A * (K * ∑ t, ‖a t‖) := by
    calc
      A^2 = ∑ r, (b r)^2 := hA
      _ ≤ ∑ r, b r * ∑ t, ‖a t‖ * ‖G r t‖ := by
        apply Finset.sum_le_sum
        intro r _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hsum r) (hb0 r)
      _ = ∑ t, ‖a t‖ * ∑ r, b r * ‖G r t‖ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ ≤ ∑ t, ‖a t‖ * (A*K) :=
        Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hdot t) (norm_nonneg _))
      _ = A * (K * ∑ t, ‖a t‖) := by rw [← Finset.sum_mul]; ring
  change A ≤ _
  by_contra! hbad
  have hpos : 0 < A := lt_of_le_of_lt
    (mul_nonneg hK (Finset.sum_nonneg (fun _ _ => norm_nonneg _))) hbad
  nlinarith [mul_pos hpos (sub_pos.mpr hbad)]

/-- Exact variation mass for a polar density over a finite positive
control measure. This is an a.e. condition, not a pointwise condition. -/
theorem v233_polar_mass {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] (a : S → ℂ)
    (hunit : ∀ᵐ t ∂ν, ‖a t‖ = 1) :
    (∫ t, ‖a t‖ ∂ν) = (ν Set.univ).toReal := by
  calc
    _ = ∫ _ : S, (1 : ℝ) ∂ν := integral_congr_ae hunit
    _ = _ := by simp [integral_const, Measure.real]

/-- Actual compression of a finite simple composition against complex
masses. For distinct atoms, the sum of moduli is their total variation.
The pointwise estimates are proved by V212 for the actual words. -/
theorem v233_atomic_birth_compression {S Row : Type*} [Fintype S]
    [Fintype Row] {n : ℕ} {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (a : S → ℂ)
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (V44Value n) 2 μ)
    (mask : S → ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : S → ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (v201BirthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ t d j c i, active t d c → i ∈ mask t d j c →
      {x | v1092WordAncestor d (v1092RealLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ t d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active t d (v1092WordAncestor d p) → active t e (v1092WordAncestor e p) →
      mask t d j (v1092WordAncestor d p) ⊆ mask t e j (v1092WordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (m : ℕ) (word : S → List (ℕ × Bool)) (hlen : ∀ t, (word t).length ≤ m)
    (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ t r, active t (rdepth r).val
      (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (v23RestrictL2 μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1))
        v1092WordAncestor _ _) g) = B r g)
    : Real.sqrt (∑ r, ‖B r (∑ t, a t • v231BirthWord l w hw N μ z (mask t)
      birth φ ε (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t))‖^2) ≤
      (v1112PaperBase D m)^(2*(m+1)) * ‖z‖ * (∑ t, ‖a t‖) := by
  classical
  let F : Row → S → Lp (V44Value n) 2 μ := fun r t =>
    v231BirthWord l w hw N μ z (mask t) birth φ ε
      (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t)
  let K : ℝ := (v1112PaperBase D m)^(2*(m+1)) * ‖z‖
  have hb0 := (v1112_base_bounds D hD m m le_rfl).1
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg _)
  have hp (t : S) : Real.sqrt (∑ r, ‖B r (F r t)‖^2) ≤ K := by
    have h := v212_subtree_birth_compression l w hw N μ hμ z (mask t) (active t)
      birth hb φ ε hm D hD hε (hbirth t) (hinherit t) hpath hcol
      (word t) rdepth point (hactive t) B hB hlocal
    have hh := v231_compression_constant_mono D hD (word t).length m (hlen t)
    simpa only [F, K, v231BirthWord] using
      h.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg z))
  have h := v233_atomic_rows (fun r t => B r (F r t)) a K hK hp
  simpa only [F, K, map_sum, map_smul] using h

/-- Actual birth-local compression against a polar density with unit
modulus relative to a finite control measure. No new estimate on the
number of rows, total labels, or depths is required. -/
theorem v233_polar_birth_compression {S Row : Type*} [MeasurableSpace S]
    [Fintype Row] {n : ℕ} {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)]
    (ν : Measure S) [IsFiniteMeasure ν] (a : S → ℂ) (ha : Integrable a ν)
    (hunit : ∀ᵐ t ∂ν, ‖a t‖ = 1)
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (V44Value n) 2 μ)
    (mask : S → ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : S → ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (v201BirthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ t d j c i, active t d c → i ∈ mask t d j c →
      {x | v1092WordAncestor d (v1092RealLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ t d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active t d (v1092WordAncestor d p) → active t e (v1092WordAncestor e p) →
      mask t d j (v1092WordAncestor d p) ⊆ mask t e j (v1092WordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (m : ℕ) (word : S → List (ℕ × Bool)) (hlen : ∀ t, (word t).length ≤ m)
    (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ t r, active t (rdepth r).val
      (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (v23RestrictL2 μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1))
        v1092WordAncestor _ _) g) = B r g)
    (hF : ∀ r, Integrable (fun t => a t • v231BirthWord l w hw N μ z (mask t)
      birth φ ε (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t)) ν) :
    Real.sqrt (∑ r, ‖B r (∫ t, a t • v231BirthWord l w hw N μ z (mask t)
      birth φ ε (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t) ∂ν)‖^2) ≤
      (v1112PaperBase D m)^(2*(m+1)) * ‖z‖ * (ν Set.univ).toReal := by
  have h := v231_integrated_birth_compression ν a ha l w hw N μ hμ z mask active
    birth hb φ ε hm D hD hε hbirth hinherit hpath hcol m word hlen rdepth point
    hactive B hB hlocal hF
  rw [v233_polar_mass ν a hunit] at h
  exact h


/-- For a simple word family on a finite partition, use any upper bound
on the sum of the moduli of the partition masses (in particular the
total variation). The partition-measure API is not assumed here. -/
theorem v2331_partition_birth_compression {S Row : Type*} [Fintype S]
    [Fintype Row] {n : ℕ} {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    (a : S → ℂ) (V : ℝ) (hV : (∑ t, ‖a t‖) ≤ V)
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (V44Value n) 2 μ)
    (mask : S → ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : S → ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (v201BirthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ t d j c i, active t d c → i ∈ mask t d j c →
      {x | v1092WordAncestor d (v1092RealLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ t d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active t d (v1092WordAncestor d p) → active t e (v1092WordAncestor e p) →
      mask t d j (v1092WordAncestor d p) ⊆ mask t e j (v1092WordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (m : ℕ) (word : S → List (ℕ × Bool)) (hlen : ∀ t, (word t).length ≤ m)
    (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ t r, active t (rdepth r).val
      (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (v23RestrictL2 μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1))
        v1092WordAncestor _ _) g) = B r g)
    : Real.sqrt (∑ r, ‖B r (∑ t, a t • v231BirthWord l w hw N μ z (mask t)
      birth φ ε (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t))‖^2) ≤
      (v1112PaperBase D m)^(2*(m+1)) * ‖z‖ * V := by
  have h := v233_atomic_birth_compression a l w hw N μ hμ z mask active
    birth hb φ ε hm D hD hε hbirth hinherit hpath hcol m word hlen rdepth point
    hactive B hB hlocal
  have hb0 := (v1112_base_bounds D hD m m le_rfl).1
  exact h.trans (mul_le_mul_of_nonneg_left hV
    (mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg _)))

/-- Stability of the finite-variation estimate under norm approximation
of each row. The approximation of arbitrary complex-measure integrals
by such simple sums is still a separate obligation. -/
theorem v2331_atomic_row_limit {S : ℕ → Type*} [∀ n, Fintype (S n)] {Row : Type*} [Fintype Row]
    {Y : Row → Type*} [∀ r, NormedAddCommGroup (Y r)]
    [∀ r, NormedSpace ℂ (Y r)]
    (G : (n : ℕ) → (r : Row) → S n → Y r) (a : (n : ℕ) → S n → ℂ)
    (g : (r : Row) → Y r) (K V : ℝ) (hK : 0 ≤ K)
    (hG : ∀ n t, Real.sqrt (∑ r, ‖G n r t‖^2) ≤ K)
    (hV : ∀ n, (∑ t, ‖a n t‖) ≤ V)
    (hlim : ∀ r, Filter.Tendsto (fun n => ∑ t, a n t • G n r t)
      Filter.atTop (nhds (g r))) :
    Real.sqrt (∑ r, ‖g r‖^2) ≤ K*V := by
  classical
  have hfinite (n : ℕ) := (v233_atomic_rows (G n) (a n) K hK (hG n)).trans
    (mul_le_mul_of_nonneg_left (hV n) hK)
  have hsum (T : Finset Row) : Filter.Tendsto
      (fun n => ∑ r ∈ T, ‖∑ t, a n t • G n r t‖^2)
      Filter.atTop (nhds (∑ r ∈ T, ‖g r‖^2)) := by
    induction T using Finset.induction_on with
    | empty => simpa using (show Filter.Tendsto (fun _ : ℕ => (0:ℝ)) Filter.atTop (nhds 0) from tendsto_const_nhds)
    | @insert r T hr ih =>
      simpa only [Finset.sum_insert hr] using ((hlim r).norm.pow 2).add ih
  have hs := hsum (Finset.univ : Finset Row)
  have ht : Filter.Tendsto (fun n => Real.sqrt (∑ r, ‖∑ t, a n t • G n r t‖^2))
      Filter.atTop (nhds (Real.sqrt (∑ r, ‖g r‖^2))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hs
  exact le_of_tendsto ht (Filter.Eventually.of_forall hfinite)


/-- Ordinary integration against a finite positive measure. This is the
unit-density specialization with no extra variation representation
premise; measurable integrability of the words remains explicit. -/
theorem v2331_positive_measure_birth_compression {S Row : Type*} [MeasurableSpace S]
    [Fintype Row] {n : ℕ} {Y : Row → Type*}
    [∀ r, NormedAddCommGroup (Y r)] [∀ r, NormedSpace ℂ (Y r)]
    [∀ r, CompleteSpace (Y r)]
    (ν : Measure S) [IsFiniteMeasure ν]
    (l w : ℝ) (hw : 0 < w) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ = volume.restrict (Set.Ico l (l+w)))
    (z : Lp (V44Value n) 2 μ)
    (mask : S → ℕ → ℕ → (Fin (N+1) → Bool) → Finset (Fin n))
    (active : S → ℕ → (Fin (N+1) → Bool) → Prop)
    (birth : Fin n → Set ℝ) (hb : ∀ i, MeasurableSet (birth i))
    (φ : ℝ → Fin n → ℂ) (ε : Fin n → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (v201BirthColumn birth φ ε i) μ)
    (D : ℝ) (hD : 2 ≤ D) (hε : ∀ i, 1/D ≤ ε i)
    (hbirth : ∀ t d j c i, active t d c → i ∈ mask t d j c →
      {x | v1092WordAncestor d (v1092RealLeaf l w (N+1) x) = c} ∩ Set.Ico l (l+w) ⊆ birth i)
    (hinherit : ∀ t d e, d ≤ e → ∀ j (p : Fin (N+1) → Bool),
      active t d (v1092WordAncestor d p) → active t e (v1092WordAncestor e p) →
      mask t d j (v1092WordAncestor d p) ⊆ mask t e j (v1092WordAncestor e p))
    (hpath : ∀ᵐ x ∂μ, ((Finset.univ.filter (fun i => x ∈ birth i)).card : ℝ) ≤ D)
    (hcol : ∀ i, ∀ᵐ x ∂μ, x ∈ birth i → ‖v44PrivateColumn φ ε i x‖ ≤ D)
    (m : ℕ) (word : S → List (ℕ × Bool)) (hlen : ∀ t, (word t).length ≤ m)
    (rdepth : Row → Fin (N+1)) (point : Row → ℝ)
    (hactive : ∀ t r, active t (rdepth r).val
      (v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))))
    (B : (r : Row) → Lp (V44Value n) 2 μ →L[ℂ] Y r)
    (hB : ∀ g, (∑ r, ‖B r g‖^2) ≤ ‖g‖^2)
    (hlocal : ∀ r g, B r (v23RestrictL2 μ
      {x | v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) x) =
        v1092WordAncestor (rdepth r).val (v1092RealLeaf l w (N+1) (point r))}
      (v1092_cell_measurable (v1092RealLeaf l w (N+1)) (v1092_real_leaf_measurable l w hw (N+1))
        v1092WordAncestor _ _) g) = B r g)
    (hF : ∀ r, Integrable (fun t => v231BirthWord l w hw N μ z (mask t)
      birth φ ε (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t)) ν) :
    Real.sqrt (∑ r, ‖B r (∫ t, v231BirthWord l w hw N μ z (mask t)
      birth φ ε (v201_birth_column_memLp μ birth φ ε D (by linarith) hm hcol)
      (rdepth r) (point r) (word t) ∂ν)‖^2) ≤
      (v1112PaperBase D m)^(2*(m+1)) * ‖z‖ * (ν Set.univ).toReal := by
  have h := v233_polar_birth_compression ν (fun _ : S => (1:ℂ))
    (integrable_const _) (Filter.Eventually.of_forall (fun _ => norm_one))
    l w hw N μ hμ z mask active birth hb φ ε hm D hD hε hbirth hinherit
    hpath hcol m word hlen rdepth point hactive B hB hlocal
    (fun r => by simpa only [one_smul] using hF r)
  simpa only [one_smul] using h

end OpenAI086
