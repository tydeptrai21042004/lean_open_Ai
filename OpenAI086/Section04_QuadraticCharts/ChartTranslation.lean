import OpenAI086.Section04_QuadraticCharts.ReturnCovariance
import OpenAI086.Versioned.PaperV54ChartPhase

/-! V115: actual bilinear chart summands and shifted finite lattice sums
for Lemma 4.3, pp. 16–17. The finite index set must contain the active
amplitude terms in both charts, after reindexing. The overlap and cutoff
bounds are explicit until the Gevrey lattice-support bridge is proved.
These source candidates have not been kernel checked. -/
namespace OpenAI086

noncomputable def v115Phase (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

theorem v115_phase_add (s t : ℝ) :
    v115Phase (s+t) = v115Phase s * v115Phase t := by
  unfold v115Phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem v115_phase_norm (s : ℝ) : ‖v115Phase s‖ = 1 := by
  unfold v115Phase
  rw [Complex.norm_exp]
  simp

theorem v115_phase_zero : v115Phase 0 = 1 := by
  simp [v115Phase]

theorem v115_phase_one : v115Phase 1 = 1 := by
  unfold v115Phase
  have he : Complex.I * ((2 * Real.pi * (1:ℝ) : ℝ) : ℂ) =
      2 * (Real.pi:ℂ) * Complex.I := by push_cast; ring
  rw [he]
  first | exact Complex.exp_two_pi_mul_I | exact?

theorem v115_phase_nat (n : ℕ) : v115Phase (n:ℝ) = 1 := by
  induction n with
  | zero => simpa using v115_phase_zero
  | succ n ih => rw [Nat.cast_succ, v115_phase_add, ih, v115_phase_one, mul_one]

theorem v115_phase_int (j : ℤ) : v115Phase (j:ℝ) = 1 := by
  cases j with
  | ofNat n => simpa using v115_phase_nat n
  | negSucc n =>
    have hc : ((Int.negSucc n : ℤ):ℝ) = -((n+1:ℕ):ℝ) := by
      simp [Int.cast_negSucc, Nat.cast_succ]
    rw [hc]
    have h := v115_phase_add (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ)
    rw [neg_add_cancel, v115_phase_zero, v115_phase_nat, mul_one] at h
    exact h.symm

theorem v115_phase_period (s : ℝ) (j : ℤ) : v115Phase (s-(j:ℝ)) = v115Phase s := by
  rw [sub_eq_add_neg, v115_phase_add, ← Int.cast_neg, v115_phase_int, mul_one]

/-- Clearing the denominators of C makes the translated lattice term
    integral. K is the integer matrix P*C. -/
theorem v115_lattice_pair_integral {d : ℕ} (P : ℕ)
    (C : Fin d → Fin d → ℝ) (K : Fin d → Fin d → ℤ)
    (a n : Fin d → ℤ) (hK : ∀ i j, (K i j:ℝ) = (P:ℝ)*C i j) :
    (∑ i, ∑ j, ((P:ℝ)*(a i:ℝ))*C i j*(n j:ℝ)) =
      ((∑ i, ∑ j, a i*K i j*n j : ℤ):ℝ) := by
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hK]
  ring

section Chart
variable {X E : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup E] [Module ℝ E]

/-- Ordinary quadratic phase and the horizontal chart phase, in precisely
    the bilinear convention of the manuscript. -/
def v115ChartPhase
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ) (z : X) (n : E) : ℝ :=
  B z z + b z + C (V z) (V z-n)

/-- Constant part of the translation phase. -/
def v115ReturnConstant
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (b : X →ₗ[ℝ] ℝ) (h : X) (m d : E) : ℝ :=
  B h h + b h + C m d + C d d

/-- Exact factorization of the shifted phase, with the lattice contribution
    kept explicit. No bound on V, B, b or m is used. -/
theorem v115_phase_increment
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ) (z h : X) (n m d : E)
    (hv : V h = m+d) (hs : B h z = B z h) :
    v115ChartPhase C B V b (z+h) (n+m) =
      v115ChartPhase C B V b z n +
      (v112ReturnPair C B V z h m + v115ReturnConstant C B b h m d) +
      C d (V z-n) - C m n := by
  have hi := v54_chart_total_increment C B V b z h n m d hv hs
  unfold v115ChartPhase v112ReturnPair v115ReturnConstant
  linarith

/-- A chart summand after multiplication by the spatial cutoff. -/
def v115ChartTerm (e : ℝ → ℂ)
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ)
    (θ : X → ℂ) (χ : E → ℂ) (z : X) (n : E) : ℂ :=
  θ z * χ (V z-n) * e (v115ChartPhase C B V b z n)

/-- The error for a shifted chart summand depends only on the cutoff
    changes and the residual phase. Integer-periodicity of the phase is
    isolated as a premise and supplied by v115_phase_period. -/
theorem v115_chart_term_error (e : ℝ → ℂ)
    (headd : ∀ s t, e (s+t) = e s * e t)
    (henorm : ∀ s, ‖e s‖ = 1)
    (heperiod : ∀ (s : ℝ) (j : ℤ), e (s-(j:ℝ)) = e s)
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ)
    (θ : X → ℂ) (χ : E → ℂ) (z h : X) (n m d : E)
    (hv : V h = m+d) (hs : B h z = B z h)
    (j : ℤ) (hj : C m n = (j:ℝ))
    (A U da db dp : ℝ) (hθ : ‖θ z‖ ≤ A)
    (hχ : ‖χ (V z-n)‖ ≤ U) (hχ' : ‖χ (V z-n+d)‖ ≤ U)
    (hdθ : ‖θ (z+h)-θ z‖ ≤ da)
    (hdχ : ‖χ (V z-n+d)-χ (V z-n)‖ ≤ db)
    (hdp : ‖e (C d (V z-n))-1‖ ≤ dp) :
    ‖v115ChartTerm e C B V b θ χ (z+h) (n+m) -
      e (v112ReturnPair C B V z h m + v115ReturnConstant C B b h m d) *
        v115ChartTerm e C B V b θ χ z n‖ ≤ da*U+A*db+A*U*dp := by
  have hw : V (z+h)-(n+m) = V z-n+d := by
    rw [map_add, hv]
    abel
  have hphase := v115_phase_increment C B V b z h n m d hv hs
  rw [hj] at hphase
  unfold v115ChartTerm
  rw [hw, hphase, heperiod,
    headd (v115ChartPhase C B V b z n +
      (v112ReturnPair C B V z h m + v115ReturnConstant C B b h m d)) (C d (V z-n)),
    headd (v115ChartPhase C B V b z n)
      (v112ReturnPair C B V z h m + v115ReturnConstant C B b h m d)]
  let p := e (v115ChartPhase C B V b z n)
  let q := e (v112ReturnPair C B V z h m + v115ReturnConstant C B b h m d)
  let r := e (C d (V z-n))
  change ‖θ (z+h)*χ (V z-n+d)*(p*q*r)-q*(θ z*χ (V z-n)*p)‖ ≤ _
  have hfact : θ (z+h)*χ (V z-n+d)*(p*q*r)-q*(θ z*χ (V z-n)*p) =
      (p*q)*(θ (z+h)*χ (V z-n+d)*r-θ z*χ (V z-n)) := by ring
  rw [hfact]
  simp only [norm_mul, show ‖p‖ = 1 from henorm _,
    show ‖q‖ = 1 from henorm _, one_mul]
  exact v113_cutoff_product_error _ _ _ _ r A U da db dp hθ hχ' hχ
    (henorm _) hdθ hdχ hdp

/-- Translation is a genuine bijection of the finite lattice index set.
    It is used on a finite common support, not on all horizontal points. -/
def v115TranslateIndex (m : E) : E ≃ E where
  toFun n := n+m
  invFun n := n-m
  left_inv n := by abel
  right_inv n := by abel

/-- Reindexing the translated finite lattice sum and applying the
    per-term bound. The cardinality here is the *common local support*.
    This is the pointwise chart-error step preceding the L¹ estimate. -/
theorem v115_shifted_chart_sum {ι : Type*} [AddCommGroup ι]
    (S : Finset ι) (m : ι) (f g : ι → ℂ) (u : ℂ) (ε : ℝ)
    (herr : ∀ n ∈ S, ‖f (n+m)-u*g n‖ ≤ ε) :
    ‖(∑ n ∈ S.map (v115TranslateIndex m).toEmbedding, f n) -
      u*(∑ n ∈ S, g n)‖ ≤ (S.card:ℝ)*ε := by
  rw [Finset.sum_map, Finset.mul_sum]
  exact v113_sum_chart_errors S (fun n => f (n+m)) (fun n => u*g n) ε herr

/-- The chart sum with the actual complex exponential. Each hypothesis is
    local to the common support; no finite global frequency cutoff is assumed. -/
theorem v115_chart_translation_bound
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ)
    (θ : X → ℂ) (χ : E → ℂ) (z h : X) (m d : E) (S : Finset E)
    (hv : V h = m+d) (hs : B h z = B z h)
    (hint : ∀ n ∈ S, ∃ j : ℤ, C m n = (j:ℝ))
    (A U da db dp : ℝ) (hθ : ‖θ z‖ ≤ A)
    (hdθ : ‖θ (z+h)-θ z‖ ≤ da)
    (hχ : ∀ n ∈ S, ‖χ (V z-n)‖ ≤ U)
    (hχ' : ∀ n ∈ S, ‖χ (V z-n+d)‖ ≤ U)
    (hdχ : ∀ n ∈ S, ‖χ (V z-n+d)-χ (V z-n)‖ ≤ db)
    (hdp : ∀ n ∈ S, ‖v115Phase (C d (V z-n))-1‖ ≤ dp) :
    ‖(∑ n ∈ S.map (v115TranslateIndex m).toEmbedding,
          v115ChartTerm v115Phase C B V b θ χ (z+h) n) -
        v115Phase (v112ReturnPair C B V z h m + v115ReturnConstant C B b h m d)*
          (∑ n ∈ S, v115ChartTerm v115Phase C B V b θ χ z n)‖ ≤
      (S.card:ℝ)*(da*U+A*db+A*U*dp) := by
  apply v115_shifted_chart_sum
  intro n hn
  obtain ⟨j,hj⟩ := hint n hn
  exact v115_chart_term_error v115Phase v115_phase_add v115_phase_norm v115_phase_period
    C B V b θ χ z h n m d hv hs j hj A U da db dp hθ (hχ n hn) (hχ' n hn)
    hdθ (hdχ n hn) (hdp n hn)

/-- Actual lattice-indexed finite summation: the integer index translates
    by a lattice vector, and the additive embedding gives exactly the
    horizontal shift. This is valid for the embedding ℤ^d → ℝ^d. -/
theorem v115_lattice_translation_bound {ι : Type*} [AddCommGroup ι]
    (L : ι →+ E) (m : ι) (d : E) (S : Finset ι)
    (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (V : X →ₗ[ℝ] E) (b : X →ₗ[ℝ] ℝ)
    (θ : X → ℂ) (χ : E → ℂ) (z h : X)
    (hv : V h = L m+d) (hs : B h z = B z h)
    (hint : ∀ n ∈ S, ∃ j : ℤ, C (L m) (L n) = (j:ℝ))
    (A U da db dp : ℝ) (hθ : ‖θ z‖ ≤ A)
    (hdθ : ‖θ (z+h)-θ z‖ ≤ da)
    (hχ : ∀ n ∈ S, ‖χ (V z-L n)‖ ≤ U)
    (hχ' : ∀ n ∈ S, ‖χ (V z-L n+d)‖ ≤ U)
    (hdχ : ∀ n ∈ S, ‖χ (V z-L n+d)-χ (V z-L n)‖ ≤ db)
    (hdp : ∀ n ∈ S, ‖v115Phase (C d (V z-L n))-1‖ ≤ dp) :
    ‖(∑ n ∈ S.map (v115TranslateIndex m).toEmbedding,
          v115ChartTerm v115Phase C B V b θ χ (z+h) (L n)) -
        v115Phase (v112ReturnPair C B V z h (L m) + v115ReturnConstant C B b h (L m) d)*
          (∑ n ∈ S, v115ChartTerm v115Phase C B V b θ χ z (L n))‖ ≤
      (S.card:ℝ)*(da*U+A*db+A*U*dp) := by
  apply v115_shifted_chart_sum
  intro n hn
  obtain ⟨j,hj⟩ := hint n hn
  rw [map_add]
  exact v115_chart_term_error v115Phase v115_phase_add v115_phase_norm v115_phase_period
    C B V b θ χ z h (L n) (L m) d hv hs j hj A U da db dp hθ (hχ n hn) (hχ' n hn)
    hdθ (hdχ n hn) (hdp n hn)

end Chart

/-- Obtain the residual phase bound on the union of the old and shifted
    supports. In the shifted-only case the old displacement is controlled
    by the support radius plus the return residual. -/
theorem v115_residual_on_support {E : Type*} [SeminormedAddCommGroup E]
    (w d : E) (R : ℝ) (hd : ‖d‖ ≤ 1)
    (hw : ‖w‖ ≤ R ∨ ‖w+d‖ ≤ R) : ‖w‖ ≤ R+1 := by
  rcases hw with hw | hw
  · linarith
  · have ht := norm_add_le (w+d) (-d)
    have he : w+d+(-d) = w := by abel
    rw [he, norm_neg] at ht
    linarith

end OpenAI086
