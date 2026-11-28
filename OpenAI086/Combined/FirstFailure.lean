import Mathlib

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.FirstFailure
section

/-!
# OpenAI #086, §9.1: first-failing-role convention

A role called the *first* failure must have all preceding roles passing;
roles after it are unrestricted. The implementation below is a finite
three-role model, not a replacement for Lemma 9.1's analytic scale count.
-/

namespace OpenAI086

/-- `true` means the role failed. -/
def firstFailure3 (bad : Fin 3 → Bool) : Option (Fin 3) :=
  if bad 0 then some 0 else if bad 1 then some 1
  else if bad 2 then some 2 else none

/-- Failure in role 1 requires role 0 to have passed. -/
theorem first_failure_one_iff (bad : Fin 3 → Bool) :
    firstFailure3 bad = some 1 ↔
      bad 0 = false ∧ bad 1 = true := by
  cases h0 : bad 0 <;> cases h1 : bad 1 <;>
    simp [firstFailure3, h0, h1]

/-- Failure in role 2 requires roles 0 and 1 to have passed. -/
theorem first_failure_two_iff (bad : Fin 3 → Bool) :
    firstFailure3 bad = some 2 ↔
      bad 0 = false ∧ bad 1 = false ∧ bad 2 = true := by
  cases h0 : bad 0 <;> cases h1 : bad 1 <;> cases h2 : bad 2 <;>
    simp [firstFailure3, h0, h1, h2]

end OpenAI086

end

-- Original module: OpenAI086.FirstFailureAnyRole
section

/-!
# First-failing-role decomposition at arbitrary finite arity (§9.1)

In the first-success sampling argument the first failed role has all
PRECEDING roles successful; later roles are unrestricted. This module
makes that convention exact for an arbitrary list of Boolean tests,
not only for the fixed three/four-role cases covered elsewhere.

It does not prove the probabilistic moment bounds of Section 9.1.
-/

namespace OpenAI086

/-- Zero-based index of the FIRST failed test; none if every test passed. -/
def firstFailureIndex : List Bool → Option ℕ
  | [] => none
  | false :: _ => some 0
  | true :: bs => (firstFailureIndex bs).map Nat.succ

/-- No failed role is equivalent to success of every role. -/
theorem firstFailureIndex_none_iff_all_true (bs : List Bool) :
    firstFailureIndex bs = none ↔ ∀ b ∈ bs, b = true := by
  induction bs with
  | nil => simp [firstFailureIndex]
  | cons b bs ih =>
      cases b <;> simp [firstFailureIndex, ih]

/-- If the first `n` roles pass and the next one fails, the recorded
failure is exactly at `n`, regardless of what happens afterward. -/
theorem firstFailureIndex_true_prefix
    (n : ℕ) (tail : List Bool) :
    firstFailureIndex (List.replicate n true ++ false :: tail) = some n := by
  induction n with
  | zero => simp [firstFailureIndex]
  | succ n ih =>
      simp [List.replicate_succ, firstFailureIndex, ih]

end OpenAI086

end

-- Original module: OpenAI086.FirstFailureFour
section

/-!
# Section 9.1: four-role first-failure masks

A trial is assigned to its first failing role. This imposes success
for all *earlier* roles, not for later roles. This file extends the
three-role finite Boolean check to the four-role case in §9.1.
It does not prove the analytic sparse-counting result in Lemma 9.1.
-/

namespace OpenAI086

/-- Return the first failing role among the four roles. -/
def firstFailure4 (bad : Fin 4 → Bool) : Option (Fin 4) :=
  if bad 0 then some 0 else if bad 1 then some 1
  else if bad 2 then some 2 else if bad 3 then some 3 else none

/-- The first role fails exactly when it is marked bad. -/
theorem first_failure_four_zero_iff (bad : Fin 4 → Bool) :
    firstFailure4 bad = some 0 ↔ bad 0 = true := by
  cases h0 : bad 0 <;> cases h1 : bad 1 <;>
    cases h2 : bad 2 <;> cases h3 : bad 3 <;>
    simp [firstFailure4, h0, h1, h2, h3]

/-- Failing at role one requires the preceding role to pass. -/
theorem first_failure_four_one_iff (bad : Fin 4 → Bool) :
    firstFailure4 bad = some 1 ↔
      bad 0 = false ∧ bad 1 = true := by
  cases h0 : bad 0 <;> cases h1 : bad 1 <;>
    cases h2 : bad 2 <;> cases h3 : bad 3 <;>
    simp [firstFailure4, h0, h1, h2, h3]

/-- Failing at role two requires roles zero and one to pass. -/
theorem first_failure_four_two_iff (bad : Fin 4 → Bool) :
    firstFailure4 bad = some 2 ↔
      bad 0 = false ∧ bad 1 = false ∧ bad 2 = true := by
  cases h0 : bad 0 <;> cases h1 : bad 1 <;>
    cases h2 : bad 2 <;> cases h3 : bad 3 <;>
    simp [firstFailure4, h0, h1, h2, h3]

/-- Failing at the final role requires all three previous roles to pass. -/
theorem first_failure_four_three_iff (bad : Fin 4 → Bool) :
    firstFailure4 bad = some 3 ↔
      bad 0 = false ∧ bad 1 = false ∧ bad 2 = false ∧ bad 3 = true := by
  cases h0 : bad 0 <;> cases h1 : bad 1 <;>
    cases h2 : bad 2 <;> cases h3 : bad 3 <;>
    simp [firstFailure4, h0, h1, h2, h3]

/-- A successful trial has no failing role. -/
theorem first_failure_four_none_iff (bad : Fin 4 → Bool) :
    firstFailure4 bad = none ↔
      bad 0 = false ∧ bad 1 = false ∧ bad 2 = false ∧ bad 3 = false := by
  cases h0 : bad 0 <;> cases h1 : bad 1 <;>
    cases h2 : bad 2 <;> cases h3 : bad 3 <;>
    simp [firstFailure4, h0, h1, h2, h3]

end OpenAI086

end

-- Original module: OpenAI086.VariableFirstSuccess
section

/-!
# Nonstationary first-success identities for the mode-height selection (§9.1)

The manuscript samples heights until the first height where every chosen
mode is good.  The finite-horizon probability bookkeeping does **not**
require identical success probabilities.  This file proves the exact
identity for an arbitrary sequence of conditional failure probabilities,
and obtains uniform exponential survival bounds whenever those probabilities
are bounded by a common `r < 1`.

No independence, mode coherence, or analytic distributional claim is smuggled
into these lemmas.  The application to mode masks in §9.1 is still open.
-/

namespace OpenAI086

/-- Survival mass after `N` consecutive failures, allowing a different
conditional failure probability at every trial. -/
def variableFailureSurvival (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => variableFailureSurvival q n * q n

/-- The mass of a first success at trial `n`. -/
def variableFirstSuccessMass (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  variableFailureSurvival q n * (1 - q n)

/-- One-step conservation of mass, with no stochastic assumptions beyond
the scalar conditional failure weights. -/
theorem variable_success_mass_step (q : ℕ → ℝ) (n : ℕ) :
    variableFirstSuccessMass q n + variableFailureSurvival q (n + 1) =
      variableFailureSurvival q n := by
  simp only [variableFirstSuccessMass, variableFailureSurvival]
  ring

/-- Exact finite identity: first-success masses plus the mass of having
failed all `N` trials are one.  No limit or normalization is omitted. -/
theorem variable_first_success_identity (q : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, variableFirstSuccessMass q n) +
      variableFailureSurvival q N = 1 := by
  induction N with
  | zero => simp [variableFailureSurvival]
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep := variable_success_mass_step q N
      linarith

/-- Survival is nonnegative under bona fide failure probabilities. -/
theorem variable_survival_nonnegative (q : ℕ → ℝ)
    (hq : ∀ n, 0 ≤ q n) (N : ℕ) :
    0 ≤ variableFailureSurvival q N := by
  induction N with
  | zero => simp [variableFailureSurvival]
  | succ N ih =>
      change 0 ≤ variableFailureSurvival q N * q N
      exact mul_nonneg ih (hq N)

/-- Bounding every trial's failure probability by `r` yields the sharp
uniform product bound. In particular this does not grow with N. -/
theorem variable_survival_le_geometric (q : ℕ → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hq0 : ∀ n, 0 ≤ q n)
    (hqmax : ∀ n, q n ≤ r) (N : ℕ) :
    variableFailureSurvival q N ≤ r ^ N := by
  induction N with
  | zero => simp [variableFailureSurvival]
  | succ N ih =>
      calc
        variableFailureSurvival q (N + 1) =
            variableFailureSurvival q N * q N := rfl
        _ ≤ r ^ N * q N :=
            mul_le_mul_of_nonneg_right ih (hq0 N)
        _ ≤ r ^ N * r :=
            mul_le_mul_of_nonneg_left (hqmax N) (pow_nonneg hr N)
        _ = r ^ (N + 1) := by rw [pow_succ]

/-- Finite first-success probability is at most one. -/
theorem variable_first_success_le_one (q : ℕ → ℝ)
    (hq : ∀ n, 0 ≤ q n) (N : ℕ) :
    (∑ n ∈ Finset.range N, variableFirstSuccessMass q n) ≤ 1 := by
  have hmass := variable_first_success_identity q N
  have hsurv := variable_survival_nonnegative q hq N
  linarith

/-- A non-stationary first-success process with common failure bound
`r` has succeeded by time N with mass at least `1 - r^N`. -/
theorem variable_first_success_ge_one_sub_geometric
    (q : ℕ → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hq0 : ∀ n, 0 ≤ q n)
    (hqmax : ∀ n, q n ≤ r) (N : ℕ) :
    1 - r ^ N ≤ ∑ n ∈ Finset.range N, variableFirstSuccessMass q n := by
  have hmass := variable_first_success_identity q N
  have hsurv := variable_survival_le_geometric q r hr hq0 hqmax N
  linarith

end OpenAI086

end
