import OpenAI086.Section09_SparseCounting.FutureCovers

/-! V120: finite-grid sumsets, minimal-growth subset selection, and the
Petridis translate-increment argument on actual finite additive sets.
The grid approximation and the polynomial cover of the neighborhoods
must still be connected to the real-frequency hypotheses. -/
namespace OpenAI086

noncomputable def v120Sumset {G : Type*} [Add G] (A B : Finset G) : Finset G := by
  classical
  exact (A.product B).image (fun p => p.1+p.2)

theorem v120_mem_sumset {G : Type*} [Add G] (A B : Finset G) (x : G) :
    x ∈ v120Sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, x = a+b := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp (show x ∈ (A.product B).image (fun p => p.1+p.2) from h)
    exact ⟨a,(Finset.mem_product.mp hab).1,b,(Finset.mem_product.mp hab).2,he.symm⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩

noncomputable def v120Translate {G : Type*} [Add G] (A : Finset G) (c : G) : Finset G := by
  classical
  exact A.image (fun a => a+c)

theorem v120_translate_card {G : Type*} [AddRightCancelSemigroup G] (A : Finset G) (c : G) :
    (v120Translate A c).card = A.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro a _ b _ hab
  exact add_right_cancel hab

theorem v120_sumset_insert {G : Type*} [Add G] [DecidableEq G] (A C : Finset G) (c : G) :
    v120Sumset A (insert c C) = v120Translate A c ∪ v120Sumset A C := by
  classical
  ext x
  simp only [v120_mem_sumset,Finset.mem_union,v120Translate,Finset.mem_image,Finset.mem_insert]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    rcases hb with rfl | hb
    · exact Or.inl ⟨a,ha,rfl⟩
    · exact Or.inr ⟨a,ha,b,hb,rfl⟩
  · rintro (⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,rfl⟩)
    · exact ⟨a,ha,c,Or.inl rfl,rfl⟩
    · exact ⟨a,ha,b,Or.inr hb,rfl⟩

theorem v120_sumset_mono {G : Type*} [Add G] {A A' B B' : Finset G}
    (ha : A ⊆ A') (hb : B ⊆ B') : v120Sumset A B ⊆ v120Sumset A' B' := by
  intro x hx
  obtain ⟨a,haa,b,hbb,rfl⟩ := (v120_mem_sumset A B x).mp hx
  exact (v120_mem_sumset A' B' (a+b)).mpr ⟨a,ha haa,b,hb hbb,rfl⟩

theorem v120_sumset_assoc {G : Type*} [AddSemigroup G] (A B C : Finset G) :
    v120Sumset (v120Sumset A B) C = v120Sumset A (v120Sumset B C) := by
  ext x
  simp only [v120_mem_sumset]
  constructor
  · rintro ⟨y,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
    exact ⟨a,ha,b+c,⟨b,hb,c,hc,rfl⟩,add_assoc a b c⟩
  · rintro ⟨a,ha,y,⟨b,hb,c,hc,rfl⟩,rfl⟩
    exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,c,hc,(add_assoc a b c).symm⟩

/-- Select a true minimum of the expansion ratio over nonempty subsets. -/
theorem v120_minimal_growth {G : Type*} [Add G] (Z B : Finset G) (hZ : Z.Nonempty) :
    ∃ X : Finset G, X ⊆ Z ∧ X.Nonempty ∧
      ∀ Y : Finset G, Y ⊆ Z →
        ((v120Sumset X B).card:ℝ)/(X.card:ℝ)*(Y.card:ℝ) ≤ (v120Sumset Y B).card := by
  classical
  let F := Z.powerset.filter Finset.Nonempty
  have hf : F.Nonempty := ⟨Z,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h),hZ⟩⟩
  obtain ⟨X,hX,hmax⟩ := Finset.exists_max_image F
    (fun Y => -((v120Sumset Y B).card:ℝ)/(Y.card:ℝ)) hf
  have hx := Finset.mem_filter.mp hX
  refine ⟨X,Finset.mem_powerset.mp hx.1,hx.2,?_⟩
  intro Y hY
  by_cases hy : Y.Nonempty
  · have hmem : Y ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY,hy⟩
    have h := hmax Y hmem
    have hp : 0 < (Y.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hy
    apply (le_div_iff₀ hp).mp
    linarith
  · have he : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hy
    simp [he,v120Sumset]

/-- A single translate increment: inclusion-exclusion and minimality
control the number of newly added points. This is the key Petridis
step, on genuine finite sumsets rather than scalar proxy variables. -/
theorem v120_translate_increment {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X B C : Finset G) (c : G) (r : ℝ)
    (hX : ((v120Sumset X B).card:ℝ) = r*(X.card:ℝ))
    (hmin : ∀ Y ⊆ X, r*(Y.card:ℝ) ≤ (v120Sumset Y B).card) :
    ((v120Sumset (v120Sumset X B) (insert c C)).card:ℝ) -
      ((v120Sumset (v120Sumset X B) C).card:ℝ) ≤
      r*(((v120Sumset X (insert c C)).card:ℝ)-((v120Sumset X C).card:ℝ)) := by
  classical
  let Y := X.filter (fun x => x+c ∈ v120Sumset X C)
  have hY : Y ⊆ X := Finset.filter_subset _ _
  have hinter : v120Translate Y c = v120Translate X c ∩ v120Sumset X C := by
    ext z
    simp only [v120Translate,Finset.mem_image,Finset.mem_inter, Y, Finset.mem_filter]
    constructor
    · rintro ⟨x,⟨hx,hc⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hc⟩
    · rintro ⟨⟨x,hx,rfl⟩,hc⟩
      exact ⟨x,⟨hx,hc⟩,rfl⟩
  have hsub : v120Translate (v120Sumset Y B) c ⊆
      v120Translate (v120Sumset X B) c ∩ v120Sumset (v120Sumset X B) C := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (show z ∈ (v120Sumset Y B).image (fun a => a+c) from hz)
    obtain ⟨x,hx,b,hb,rfl⟩ := (v120_mem_sumset Y B y).mp hy
    have hx' := Finset.mem_filter.mp hx
    apply Finset.mem_inter.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨x+b,(v120_mem_sumset X B _).mpr ⟨x,hx'.1,b,hb,rfl⟩,rfl⟩
    · obtain ⟨a,ha,t,ht,he⟩ := (v120_mem_sumset X C (x+c)).mp hx'.2
      exact (v120_mem_sumset (v120Sumset X B) C _).mpr
        ⟨a+b,(v120_mem_sumset X B _).mpr ⟨a,ha,b,hb,rfl⟩,t,ht,by
          calc
            x+b+c = (x+c)+b := by ac_rfl
            _ = (a+t)+b := by rw [he]
            _ = a+b+t := by ac_rfl⟩
  have hc := Finset.card_le_card hsub
  rw [v120_translate_card] at hc
  have hc' : ((v120Sumset Y B).card:ℝ) ≤
      ((v120Translate (v120Sumset X B) c ∩ v120Sumset (v120Sumset X B) C).card:ℝ) := by exact_mod_cast hc
  have h1 := Finset.card_union_add_card_inter (v120Translate X c) (v120Sumset X C)
  rw [← v120_sumset_insert,← hinter,v120_translate_card,v120_translate_card] at h1
  have h1' : ((v120Sumset X (insert c C)).card:ℝ)+(Y.card:ℝ) =
      (X.card:ℝ)+((v120Sumset X C).card:ℝ) := by exact_mod_cast h1
  have h2 := Finset.card_union_add_card_inter (v120Translate (v120Sumset X B) c) (v120Sumset (v120Sumset X B) C)
  rw [← v120_sumset_insert,v120_translate_card] at h2
  have h2' : ((v120Sumset (v120Sumset X B) (insert c C)).card:ℝ)+
      ((v120Translate (v120Sumset X B) c ∩ v120Sumset (v120Sumset X B) C).card:ℝ) =
      ((v120Sumset X B).card:ℝ)+((v120Sumset (v120Sumset X B) C).card:ℝ) := by exact_mod_cast h2
  nlinarith only [h1', h2', hc', hX, hmin Y hY, congrArg (fun t : ℝ => r*t) h1']

/-- Iterate the increment inequality for an arbitrary finite set of
translates. This is the growth lemma used before the m-fold iteration. -/
theorem v120_petridis {G : Type*} [AddCommGroup G] (X B C : Finset G) (r : ℝ)
    (hX : ((v120Sumset X B).card:ℝ) = r*(X.card:ℝ))
    (hmin : ∀ Y ⊆ X, r*(Y.card:ℝ) ≤ (v120Sumset Y B).card) :
    ((v120Sumset (v120Sumset X B) C).card:ℝ) ≤ r*((v120Sumset X C).card:ℝ) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [v120Sumset]
  | @insert c C hc ih =>
    have h := v120_translate_increment X B C c r hX hmin
    linarith

/-- The small-growth pigeonhole argument, with an explicit finite
polynomial envelope. The envelope comparison is a separate arithmetic
obligation when instantiated at H ≤ 100(d+1)^2. -/
theorem v120_small_growth (a : ℕ → ℝ) (N : ℕ) (h0 : 0 < a 0)
    (hN : 0 < N) (hcap : a N ≤ (2:ℝ)^N*a 0) :
    ∃ j < N, a (j+1) ≤ 2*a j := by
  by_contra! h
  have hprod : ∀ n ≤ N, (2:ℝ)^n*a 0 ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [pow_succ]
      have hh := ih (by omega)
      have ht := h n (by omega)
      linarith
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  have hh := hprod m (by omega)
  have ht := h m (by omega)
  rw [pow_succ] at hcap
  linarith

/-- The m-fold sumset; use B = -Bi for the paper's difference iteration. -/
noncomputable def v120IterSum {G : Type*} [AddCommGroup G] (B : Finset G) : ℕ → Finset G
  | 0 => {0}
  | m+1 => v120Sumset B (v120IterSum B m)

/-- Iterate the genuine translate-increment estimate to all powers. -/
theorem v120_growth_powers {G : Type*} [AddCommGroup G] (X B : Finset G) (r : ℝ)
    (hr : 0 ≤ r) (hX : ((v120Sumset X B).card:ℝ) = r*(X.card:ℝ))
    (hmin : ∀ Y ⊆ X, r*(Y.card:ℝ) ≤ (v120Sumset Y B).card) (m : ℕ) :
    ((v120Sumset X (v120IterSum B m)).card:ℝ) ≤ r^m*(X.card:ℝ) := by
  classical
  induction m with
  | zero =>
    have he : v120Sumset X (v120IterSum B 0) = X := by
      ext z
      simp [v120IterSum,v120_mem_sumset,eq_comm]
    simp [he]
  | succ m ih =>
    have h := v120_petridis X B (v120IterSum B m) r hX hmin
    rw [v120_sumset_assoc] at h
    change ((v120Sumset X (v120Sumset B (v120IterSum B m))).card:ℝ) ≤ _
    calc
      _ ≤ r*((v120Sumset X (v120IterSum B m)).card:ℝ) := h
      _ ≤ r*(r^m*(X.card:ℝ)) := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [pow_succ]; ring

end OpenAI086
