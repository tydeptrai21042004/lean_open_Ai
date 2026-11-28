import Mathlib

/-! Consolidated source modules; original declarations and proof bodies follow. -/

-- Original module: OpenAI086.ArbitraryDepthTelescoping
section

/-!
# OpenAI #086, Lemma 3.3: independent arbitrary-depth ordered telescoping

Unlike the external Rademacher--Menshov code, this proof is authored here
and uses only standard Mathlib additive homomorphisms.  It works with an
arbitrary finite list of (new, old) endomorphism pairs, even when different
operators do not commute.  The `error` field exactly records the sum of
successively propagated changes. The logarithmic square-function bound
required by Lemma 3.3 remains an independent analytic obligation.
-/

namespace OpenAI086

structure OrderedTelescopingState (E : Type*) where
  current : E
  previous : E
  error : E

/-- One noncommuting layer: update both products and propagate the error. -/
def orderedTelescopingStep
    {E : Type*} [AddCommGroup E]
    (s : OrderedTelescopingState E)
    (pq : (E →+ E) × (E →+ E)) : OrderedTelescopingState E :=
  { current := pq.1 s.current
    previous := pq.2 s.previous
    error := pq.1 s.error + (pq.1 s.previous - pq.2 s.previous) }

/-- At each new layer the propagated error equals the difference between
the new and old ordered products. No commutativity is invoked. -/
theorem orderedTelescopingStep_invariant
    {E : Type*} [AddCommGroup E]
    (s : OrderedTelescopingState E)
    (pq : (E →+ E) × (E →+ E))
    (h : s.error = s.current - s.previous) :
    (orderedTelescopingStep s pq).error =
      (orderedTelescopingStep s pq).current -
        (orderedTelescopingStep s pq).previous := by
  change pq.1 s.error + (pq.1 s.previous - pq.2 s.previous) =
    pq.1 s.current - pq.2 s.previous
  rw [h, map_sub]
  abel

/-- Arbitrary-depth telescoping invariant established by induction on
an actual list of ordered endomorphism pairs. -/
theorem orderedTelescopingFold_invariant
    {E : Type*} [AddCommGroup E]
    (pairs : List ((E →+ E) × (E →+ E)))
    (s : OrderedTelescopingState E)
    (h : s.error = s.current - s.previous) :
    (pairs.foldl orderedTelescopingStep s).error =
      (pairs.foldl orderedTelescopingStep s).current -
        (pairs.foldl orderedTelescopingStep s).previous := by
  induction pairs generalizing s with
  | nil => simpa using h
  | cons pq rest ih =>
      simp only [List.foldl_cons]
      exact ih (orderedTelescopingStep s pq)
        (orderedTelescopingStep_invariant s pq h)

/-- An arbitrary number of noncommuting layers satisfies the exact ordered
telescoping formula computed by the error accumulator. -/
theorem arbitrary_depth_ordered_telescoping
    {E : Type*} [AddCommGroup E]
    (pairs : List ((E →+ E) × (E →+ E))) (z : E) :
    (pairs.foldl orderedTelescopingStep
      ⟨z, z, (0 : E)⟩).error =
    (pairs.foldl orderedTelescopingStep
      ⟨z, z, (0 : E)⟩).current -
    (pairs.foldl orderedTelescopingStep
      ⟨z, z, (0 : E)⟩).previous := by
  apply orderedTelescopingFold_invariant
  simp

end OpenAI086

end

-- Original module: OpenAI086.OrderedProductTelescoping
section

/-!
# OpenAI #086, Lemma 3.3: algebra of ordered, noncommuting products

This is an original, exact proof of the telescoping identity used in the
second part of Lemma 3.3.  The endomorphisms need NOT commute.  It does not
prove the Rademacher--Menshov square-function estimate or all of Lemma 3.3.
-/

namespace OpenAI086

/-- The three-layer ordered telescoping formula.  Its order is crucial:
new operators appear on the left; old operators appear on the right. -/
theorem ordered_telescoping_three
    {E : Type*} [AddCommGroup E]
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : E →+ E) (z : E) :
    P₃ (P₂ (P₁ z)) - Q₃ (Q₂ (Q₁ z)) =
      P₃ (P₂ (P₁ z - Q₁ z)) +
      P₃ (P₂ (Q₁ z) - Q₂ (Q₁ z)) +
      (P₃ (Q₂ (Q₁ z)) - Q₃ (Q₂ (Q₁ z))) := by
  simp only [map_sub]
  abel

/-- A four-layer ordered telescoping formula for arbitrary additive
endomorphisms. No pair of endomorphisms is assumed to commute. -/
theorem ordered_telescoping_four
    {E : Type*} [AddCommGroup E]
    (P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ : E →+ E) (z : E) :
    P₄ (P₃ (P₂ (P₁ z))) - Q₄ (Q₃ (Q₂ (Q₁ z))) =
      P₄ (P₃ (P₂ (P₁ z - Q₁ z))) +
      P₄ (P₃ (P₂ (Q₁ z) - Q₂ (Q₁ z))) +
      P₄ (P₃ (Q₂ (Q₁ z)) - Q₃ (Q₂ (Q₁ z))) +
      (P₄ (Q₃ (Q₂ (Q₁ z))) - Q₄ (Q₃ (Q₂ (Q₁ z)))) := by
  simp only [map_sub]
  abel

end OpenAI086

end

-- Original module: OpenAI086.NoncommutingProjectionExample
section

/-!
# A concrete pair of NONCOMMUTING orthogonal projections on R²

The earlier coordinate-mask model in `CoordinateProjections.lean` is fully
commutative and therefore cannot establish OpenAI #086, Lemma 3.3. Here both
projections are self-adjoint, idempotent, norm contractions, but their ordered
products differ. This example justifies the need for a genuinely
noncommutative estimate rather than treating coordinate masks as general.
-/

namespace OpenAI086

/-- Orthogonal projection onto the first coordinate axis. -/
def axisProjection (z : ℝ × ℝ) : ℝ × ℝ := (z.1, 0)

/-- Orthogonal projection onto the diagonal {(t,t)}. -/
def diagonalProjection (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 + z.2) / 2, (z.1 + z.2) / 2)

/-- Inner product in R². -/
def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Squared Euclidean norm in R². -/
def sqNorm2 (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2

theorem axisProjection_idempotent (z : ℝ × ℝ) :
    axisProjection (axisProjection z) = axisProjection z := by
  rfl

theorem diagonalProjection_idempotent (z : ℝ × ℝ) :
    diagonalProjection (diagonalProjection z) = diagonalProjection z := by
  rcases z with ⟨x, y⟩
  apply Prod.ext
  · dsimp [diagonalProjection]
    ring
  · dsimp [diagonalProjection]
    ring

theorem axisProjection_self_adjoint (u v : ℝ × ℝ) :
    dot2 (axisProjection u) v = dot2 u (axisProjection v) := by
  rcases u with ⟨x, y⟩
  rcases v with ⟨a, b⟩
  simp [dot2, axisProjection]

theorem diagonalProjection_self_adjoint (u v : ℝ × ℝ) :
    dot2 (diagonalProjection u) v = dot2 u (diagonalProjection v) := by
  rcases u with ⟨x, y⟩
  rcases v with ⟨a, b⟩
  dsimp [dot2, diagonalProjection]
  ring

theorem axisProjection_contracts_sq (z : ℝ × ℝ) :
    sqNorm2 (axisProjection z) ≤ sqNorm2 z := by
  rcases z with ⟨x, y⟩
  dsimp [sqNorm2, axisProjection]
  nlinarith [sq_nonneg y]

theorem diagonalProjection_contracts_sq (z : ℝ × ℝ) :
    sqNorm2 (diagonalProjection z) ≤ sqNorm2 z := by
  rcases z with ⟨x, y⟩
  dsimp [sqNorm2, diagonalProjection]
  nlinarith [sq_nonneg (x - y)]

/-- Both maps are orthogonal projections, yet they do not commute. -/
theorem orthogonal_projections_need_not_commute :
    axisProjection (diagonalProjection ((1 : ℝ), (0 : ℝ))) ≠
    diagonalProjection (axisProjection ((1 : ℝ), (0 : ℝ))) := by
  intro h
  have hh := congrArg Prod.snd h
  norm_num [axisProjection, diagonalProjection] at hh

end OpenAI086

end

-- Original module: OpenAI086.RowPrefixCounterexample
section

/-!
# Lemma 3.3: why the *row* estimate is not the m = 1 energy estimate

The square variation of one nested orthogonal-projection family has
a unit bound, but the first assertion of Lemma 3.3 asks about different
row operators Bν applied at *different* prefix indices.  Even with two
prefixes and a Parseval pair of rows, the corresponding best bound is
strictly greater than one.  These explicit rational data prevent an
incorrect attempt to "prove" the first assertion using only telescoping.
-/

namespace OpenAI086

/-- A real 2-vector projection onto its first coordinate. -/
def rowPrefixProjection (x : ℝ × ℝ) : ℝ × ℝ := (x.1, 0)

/-- First row of a rational orthogonal transformation. -/
def rationalRowZero (x : ℝ × ℝ) : ℝ := (3 * x.1 + 4 * x.2) / 5

/-- Second row of the same rational orthogonal transformation. -/
def rationalRowOne (x : ℝ × ℝ) : ℝ := (-4 * x.1 + 3 * x.2) / 5

/-- The two row maps form a Parseval pair, satisfying exactly the row
contraction hypothesis of Lemma 3.3 (here with equality). -/
theorem rational_rows_parseval (x : ℝ × ℝ) :
    rationalRowZero x ^ 2 + rationalRowOne x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
  dsimp [rationalRowZero, rationalRowOne]
  ring

/-- First-coordinate projection is self-adjoint with respect to the
usual real dot product. -/
theorem row_prefix_projection_selfadjoint (x y : ℝ × ℝ) :
    (rowPrefixProjection x).1 * y.1 + (rowPrefixProjection x).2 * y.2 =
      x.1 * (rowPrefixProjection y).1 + x.2 * (rowPrefixProjection y).2 := by
  simp [rowPrefixProjection]

/-- The projection is idempotent and nested below the identity. -/
theorem row_prefix_projection_idempotent (x : ℝ × ℝ) :
    rowPrefixProjection (rowPrefixProjection x) = rowPrefixProjection x := by
  rfl

/-- A completely explicit witness: the first row sees the smaller
prefix, the second row sees the larger prefix, and the resulting
squared row sum is 58/25 > 2 = ‖(1,-1)‖². -/
theorem varying_prefix_rows_need_more_than_constant_one :
    rationalRowZero (rowPrefixProjection ((1 : ℝ), -1)) ^ 2 +
      rationalRowOne ((1 : ℝ), -1) ^ 2 > (1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 := by
  norm_num [rationalRowZero, rationalRowOne, rowPrefixProjection]

end OpenAI086

end
