import OpenAI086.Native.StoppingPacking
import OpenAI086.Native.LocalQ

/-! V93: geometry of the actual V41 dyadic lattice, including negative
indices and arbitrary nested offsets. First stops are constructed as the
inclusion-maximal members of a finite bad-cell family, not postulated.
These declarations are source candidates pending a pinned-toolchain build. -/
noncomputable section
namespace OpenAI086.Native
open MeasureTheory
open scoped ENNReal BigOperators

/-- A fine cell has a parent at precisely the preceding integral depth. -/
theorem cell_parent_exists (L : V41Lattice) (I : V41Cell) :
    ∃ J : V41Cell, J.1 = I.1 - 1 ∧ v41Interval L I ⊆ v41Interval L J := by
  obtain ⟨k, hk⟩ := L.nested_boundary (I.1 - 1)
  have hn : I.1 - 1 + 1 = I.1 := by omega
  rw [hn] at hk
  have hs := L.half_scale (I.1 - 1)
  rw [hn] at hs
  let a : ℤ := (I.2 - k) / 2
  let J : V41Cell := (I.1 - 1, a)
  have ha : 2*a ≤ I.2 - k ∧ I.2 - k < 2*a+2 := by
    dsimp [a]
    omega
  have hb : 2*a+1 ≤ I.2-k+1 ∧ I.2-k+1 ≤ 2*a+2 := by omega
  have hl : (2*(a:ℝ)) ≤ (I.2:ℝ)-(k:ℝ) := by exact_mod_cast ha.1
  have hu : (I.2:ℝ)-(k:ℝ)+1 ≤ 2*(a:ℝ)+2 := by exact_mod_cast hb.2
  have hp := L.scale_pos I.1
  have hleft : v41Left L J ≤ v41Left L I := by
    unfold v41Left
    change L.offset (I.1-1) + (a:ℝ)*L.scale (I.1-1) ≤ _
    rw [hk]
    have hh : L.scale (I.1-1) = 2*L.scale I.1 := by linarith
    rw [hh]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hp.le]
  have hright : v41Left L I + L.scale I.1 ≤ v41Left L J + L.scale J.1 := by
    unfold v41Left
    change _ ≤ L.offset (I.1-1) + (a:ℝ)*L.scale (I.1-1) + L.scale (I.1-1)
    rw [hk]
    have hh : L.scale (I.1-1) = 2*L.scale I.1 := by linarith
    rw [hh]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hp.le]
  exact ⟨J, rfl, fun x hx => ⟨hleft.trans hx.1, hx.2.trans_le hright⟩⟩

/-- The ancestor at any coarser integral depth exists, by finite descent. -/
theorem cell_ancestor_steps (L : V41Lattice) (I : V41Cell) (n : ℕ) :
    ∃ J : V41Cell, J.1 = I.1 - (n : ℤ) ∧ v41Interval L I ⊆ v41Interval L J := by
  induction n with
  | zero => exact ⟨I, by simp, Set.Subset.rfl⟩
  | succ n ih =>
    obtain ⟨K, hK, hi⟩ := ih
    obtain ⟨J, hJ, hj⟩ := cell_parent_exists L K
    exact ⟨J, by omega, hi.trans hj⟩

theorem cell_ancestor_exists (L : V41Lattice) (I : V41Cell) (d : ℤ) (hd : d ≤ I.1) :
    ∃ J : V41Cell, J.1 = d ∧ v41Interval L I ⊆ v41Interval L J := by
  obtain ⟨J, hJ, hi⟩ := cell_ancestor_steps L I (I.1-d).toNat
  exact ⟨J, by omega, hi⟩

/-- If a finer interval meets a coarser interval, the finer interval is
contained in it. This also proves laminarity for shifted lattices. -/
theorem cell_subset_of_overlap (L : V41Lattice) (I J : V41Cell)
    (hd : J.1 ≤ I.1) (h : ∃ x, x ∈ v41Interval L I ∧ x ∈ v41Interval L J) :
    v41Interval L I ⊆ v41Interval L J := by
  obtain ⟨K, hK, hi⟩ := cell_ancestor_exists L I J.1 hd
  by_cases he : K = J
  · simpa [he] using hi
  · obtain ⟨x, hx, hy⟩ := h
    exact False.elim ((Set.disjoint_left.mp (cell_disjoint L K J hK he)) (hi hx) hy)

/-- The actual first bad cells, with the earliest depth selected along
 each branch. It is enough to work with the finite bad-cell collection. -/
def firstBadCells (L : V41Lattice) (B : Finset V41Cell) : Finset V41Cell := by
  classical
  exact B.filter (fun I => ¬ ∃ J ∈ B, J.1 < I.1 ∧ v41Interval L I ⊆ v41Interval L J)

theorem first_bad_mem (L : V41Lattice) (B : Finset V41Cell) (I : V41Cell) :
    I ∈ firstBadCells L B ↔ I ∈ B ∧
      ¬ ∃ J ∈ B, J.1 < I.1 ∧ v41Interval L I ⊆ v41Interval L J := by
  classical
  simp [firstBadCells]

/-- Distinct first bad cells are disjoint, irrespective of depth. -/
theorem first_bad_disjoint (L : V41Lattice) (B : Finset V41Cell) :
    Set.PairwiseDisjoint (firstBadCells L B : Set V41Cell) (v41Interval L) := by
  intro I hI J hJ hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hi := (first_bad_mem L B I).mp (show I ∈ firstBadCells L B from hI)
  have hj := (first_bad_mem L B J).mp (show J ∈ firstBadCells L B from hJ)
  rcases lt_trichotomy I.1 J.1 with h | h | h
  · exact hj.2 ⟨I, hi.1, h, cell_subset_of_overlap L J I h.le ⟨x, hy, hx⟩⟩
  · exact (Set.disjoint_left.mp (cell_disjoint L I J h hne)) hx hy
  · exact hi.2 ⟨J, hj.1, h, cell_subset_of_overlap L I J h.le ⟨x, hx, hy⟩⟩

/-- Every bad cell is contained in a first bad cell. The minimum is
chosen in the finite set of bad ancestors of the given cell. -/
theorem first_bad_covers (L : V41Lattice) (B : Finset V41Cell) (I : V41Cell) (hI : I ∈ B) :
    ∃ J ∈ firstBadCells L B, v41Interval L I ⊆ v41Interval L J := by
  classical
  let A := B.filter (fun J => v41Interval L I ⊆ v41Interval L J)
  have hA : A.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨hI, Set.Subset.rfl⟩⟩
  let depths := A.image Prod.fst
  have hd : depths.Nonempty := hA.image _
  obtain ⟨J, hJ, he⟩ := Finset.mem_image.mp (Finset.min'_mem depths hd)
  have hj := Finset.mem_filter.mp hJ
  refine ⟨J, (first_bad_mem L B J).mpr ⟨hj.1, ?_⟩, hj.2⟩
  rintro ⟨K, hK, hlt, hsub⟩
  have hk : K ∈ A := Finset.mem_filter.mpr ⟨hK, hj.2.trans hsub⟩
  have hkdepth : K.1 ∈ depths := Finset.mem_image.mpr ⟨K, hk, rfl⟩
  have hm := Finset.min'_le depths K.1 hkdepth
  change J.1 = depths.min' hd at he
  omega

/-- First-stop geometry applies to the actual one-slot mass condition.
All the bad cells may overlap; only the selected first stops are summed. -/
theorem first_bad_one_slot_packing (L : V41Lattice) (R : V41Cell)
    (B : Finset V41Cell) (g : ℝ → ℝ≥0∞)
    (hsub : ∀ I ∈ B, v41Interval L I ⊆ v41Interval L R)
    (m : ℝ≥0∞) (hm0 : m ≠ 0) (hmfin : m ≠ ⊤)
    (hroot : (∫⁻ x in v41Interval L R, g x) = m * ENNReal.ofReal (L.scale R.1))
    (hbad : ∀ I ∈ B, 16*m*ENNReal.ofReal (L.scale I.1) ≤ ∫⁻ x in v41Interval L I, g x) :
    (∑ I ∈ firstBadCells L B, ENNReal.ofReal (L.scale I.1)) ≤ ENNReal.ofReal (L.scale R.1)/16 := by
  apply one_slot_stop_packing L R (firstBadCells L B) g
    (fun I hI => hsub I ((first_bad_mem L B I).mp hI).1)
    (first_bad_disjoint L B) m hm0 hmfin hroot
  exact fun I hI => hbad I ((first_bad_mem L B I).mp hI).1

/-- A global first stop belongs to the first-stop family of any slot
that marks it. This proves the union bound without assuming disjointness
of the four separate slot families. -/
theorem first_bad_union_subset (L : V41Lattice) (B : Fin 4 → Finset V41Cell) :
    firstBadCells L (Finset.univ.biUnion B) ⊆
      Finset.univ.biUnion (fun j => firstBadCells L (B j)) := by
  classical
  intro I hI
  have hi := (first_bad_mem L (Finset.univ.biUnion B) I).mp hI
  obtain ⟨j, hj, hIj⟩ := Finset.mem_biUnion.mp hi.1
  refine Finset.mem_biUnion.mpr ⟨j, hj, (first_bad_mem L (B j) I).mpr ⟨hIj, ?_⟩⟩
  rintro ⟨J, hJ, hlt, hsub⟩
  exact hi.2 ⟨J, Finset.mem_biUnion.mpr ⟨j, hj, hJ⟩, hlt, hsub⟩

/-- The paper's first-stop quarter packing for all four slots, derived
from the actual mass tests rather than postulating the quarter bound. -/
theorem first_bad_four_slot_packing (L : V41Lattice) (R : V41Cell)
    (B : Fin 4 → Finset V41Cell) (g : Fin 4 → ℝ → ℝ≥0∞) (m : Fin 4 → ℝ≥0∞)
    (hsub : ∀ j I, I ∈ B j → v41Interval L I ⊆ v41Interval L R)
    (hm0 : ∀ j, m j ≠ 0) (hmfin : ∀ j, m j ≠ ⊤)
    (hroot : ∀ j, (∫⁻ x in v41Interval L R, g j x) = m j * ENNReal.ofReal (L.scale R.1))
    (hbad : ∀ j I, I ∈ B j → 16*m j*ENNReal.ofReal (L.scale I.1) ≤
      ∫⁻ x in v41Interval L I, g j x) :
    (∑ I ∈ firstBadCells L (Finset.univ.biUnion B), ENNReal.ofReal (L.scale I.1)) ≤
      ENNReal.ofReal (L.scale R.1)/4 := by
  classical
  calc
    _ ≤ ∑ I ∈ Finset.univ.biUnion (fun j => firstBadCells L (B j)),
          ENNReal.ofReal (L.scale I.1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (first_bad_union_subset L B) (fun _ _ _ => zero_le _)
    _ ≤ _ := four_slot_stop_packing L R (fun j => firstBadCells L (B j))
      (fun j => first_bad_one_slot_packing L R (B j) (g j) (hsub j) (m j)
        (hm0 j) (hmfin j) (hroot j) (hbad j))

/-- Construct the marked cells from the actual four mass tests. Restrict
marks to strict descendants within the supplied finite rooted tree. -/
def outerBadByMass (L : V41Lattice) (R : V41Cell) (T : Finset V41Cell)
    (g : ℝ → ℝ≥0∞) (m : ℝ≥0∞) : Finset V41Cell := by
  classical
  exact T.filter (fun I => R.1 < I.1 ∧ v41Interval L I ⊆ v41Interval L R ∧
    16*m*ENNReal.ofReal (L.scale I.1) < ∫⁻ x in v41Interval L I, g x)

def outerFirstStops (L : V41Lattice) (R : V41Cell) (T : Finset V41Cell)
    (g : Fin 4 → ℝ → ℝ≥0∞) (m : Fin 4 → ℝ≥0∞) : Finset V41Cell :=
  firstBadCells L (Finset.univ.biUnion (fun j => outerBadByMass L R T (g j) (m j)))

/-- No retained strict descendant exceeds any of the four thresholds.
This follows from first-stop coverage, not from an independent smallness
hypothesis on the retained cells. -/
theorem outer_retained_mass (L : V41Lattice) (R I : V41Cell) (T : Finset V41Cell)
    (g : Fin 4 → ℝ → ℝ≥0∞) (m : Fin 4 → ℝ≥0∞)
    (hI : I ∈ T) (hd : R.1 < I.1) (hsub : v41Interval L I ⊆ v41Interval L R)
    (hkeep : ¬ ∃ J ∈ outerFirstStops L R T g m, v41Interval L I ⊆ v41Interval L J) :
    ∀ j, (∫⁻ x in v41Interval L I, g j x) ≤ 16*m j*ENNReal.ofReal (L.scale I.1) := by
  classical
  intro j
  by_contra h
  have hb : I ∈ outerBadByMass L R T (g j) (m j) := by
    unfold outerBadByMass
    exact Finset.mem_filter.mpr ⟨hI, hd, hsub, lt_of_not_ge h⟩
  have hm : I ∈ Finset.univ.biUnion (fun j => outerBadByMass L R T (g j) (m j)) :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hb⟩
  exact hkeep (first_bad_covers L _ I hm)

/-- The first stops selected by the mass algorithm cost at most a
quarter of the root, for finite positive root averages in all slots. -/
theorem outer_first_stop_packing (L : V41Lattice) (R : V41Cell) (T : Finset V41Cell)
    (g : Fin 4 → ℝ → ℝ≥0∞) (m : Fin 4 → ℝ≥0∞)
    (hm0 : ∀ j, m j ≠ 0) (hmfin : ∀ j, m j ≠ ⊤)
    (hroot : ∀ j, (∫⁻ x in v41Interval L R, g j x) = m j*ENNReal.ofReal (L.scale R.1)) :
    (∑ I ∈ outerFirstStops L R T g m, ENNReal.ofReal (L.scale I.1)) ≤
      ENNReal.ofReal (L.scale R.1)/4 := by
  classical
  unfold outerFirstStops
  apply first_bad_four_slot_packing L R _ g m _ hm0 hmfin hroot
  · intro j I hI
    exact (Finset.mem_filter.mp hI).2.2.1
  · intro j I hI
    exact (Finset.mem_filter.mp hI).2.2.2.le

end OpenAI086.Native
